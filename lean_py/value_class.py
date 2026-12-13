"""Generate Python value classes from a Lean library's function registry."""

from __future__ import annotations

import inspect
from collections.abc import Callable
from dataclasses import field, make_dataclass
from functools import lru_cache
from threading import get_ident, local
from typing import TYPE_CHECKING, Any

from lean_py.registry import FuncInfo, py_ident

if TYPE_CHECKING:
    from lean_py.library import LeanLibrary


class _ThreadValues:
    def __init__(self, ffi):
        self.owner = get_ident()
        ffi.lib.lean_initialize_thread()
        self.finalize = ffi.lib.lean_finalize_thread
        self.get = lru_cache(maxsize=32)(lambda build, args: build(*args))

    def __del__(self):
        # Drop owned Lean references before releasing the calling thread's runtime.
        self.get.cache_clear()
        if self.owner == get_ident():
            self.finalize()


_threads = local()


def _parameters(info: FuncInfo, start: int = 0) -> list[inspect.Parameter]:
    # Older registries have no binder names. Also allow anonymous Lean binders.
    params = []
    used = {"self"}
    for i, typ in enumerate(info.params[start:], start):
        name = py_ident(info.paramNames[i]) if i < len(info.paramNames) else "_"
        if not name.isidentifier() or name == "_" or name in used:
            name = f"arg{i}"
            while name in used:
                name += "_"
        used.add(name)
        params.append(
            inspect.Parameter(
                name, inspect.Parameter.POSITIONAL_OR_KEYWORD, annotation=typ.python_annotation()
            )
        )
    return params


def build_value_class(
    lib: LeanLibrary,
    constructor: str,
    module: str,
    prepare: Callable | None,
    properties: tuple[str, ...],
    inputs: dict[str, Callable],
    results: dict[str, Callable],
) -> type:
    ctor = lib.registry.find_func(constructor)
    if ctor is None:
        raise ValueError(f"No exported constructor {constructor!r}")
    receiver = ctor.returnType
    if receiver.kind not in {"named", "opaque"} or not receiver.name:
        raise TypeError("A value class constructor must return a named Lean type")

    params = list(inspect.signature(prepare).parameters.values()) if prepare else _parameters(ctor)
    fields = []
    for p in params:
        if p.kind != p.POSITIONAL_OR_KEYWORD:
            raise TypeError("Value class fields must accept positional and keyword arguments")
        annotation = Any if p.annotation is p.empty else p.annotation
        default = field() if p.default is p.empty else field(default=p.default)
        fields.append((p.name, annotation, default))
    cls = make_dataclass(py_ident(receiver.name), fields, frozen=True, module=module)
    construct = lib[constructor]

    def build(*args):
        return construct(*(prepare(*args) if prepare else args))

    def native(instance):
        if not isinstance(instance, cls):
            raise TypeError(f"Expected {cls.__name__}, got {type(instance).__name__}")
        if not hasattr(_threads, "values"):
            _threads.values = _ThreadValues(lib.ffi)
        args = tuple(getattr(instance, p.name) for p in params)
        try:
            hash(args)
        except TypeError:
            # Mutable constructor inputs must be read afresh on each call.
            return build(*args)
        return _threads.values.get(build, args)

    def bind_method(info, name, parameters):
        call = lib[info.exportName]
        signature = inspect.Signature(parameters)
        conversions = [
            native if typ == receiver else inputs.get(p.name)
            for typ, p in zip(info.params[1:], parameters, strict=True)
        ]
        convert_result = results.get(name)

        def method(self, /, *args, **kwargs):
            bound = signature.bind(*args, **kwargs)
            values = [
                convert(v) if convert else v
                for convert, v in zip(conversions, bound.arguments.values(), strict=True)
            ]
            result = call(native(self), *values)
            return convert_result(result) if convert_result else result

        method.__name__ = name
        method.__qualname__ = f"{cls.__name__}.{name}"
        method.__module__ = module
        method.__signature__ = signature.replace(  # type: ignore[attr-defined]
            parameters=[inspect.Parameter("self", inspect.Parameter.POSITIONAL_ONLY), *parameters]
        )
        return method

    namespace = ctor.declName.rpartition(".")[0]
    methods = set()
    arguments: set[str] = set()
    for info in lib.registry.funcs:
        if (
            info == ctor
            or info.params[:1] != (receiver,)
            or info.declName.rpartition(".")[0] != namespace
        ):
            continue
        name = py_ident(info.declName)
        if hasattr(cls, name) or name in cls.__annotations__:
            raise ValueError(f"Method {name!r} collides with an attribute of {cls.__name__}")
        parameters = _parameters(info, 1)
        method = bind_method(info, name, parameters)
        if name in properties and parameters:
            raise ValueError(f"Property {name!r} takes arguments")
        setattr(cls, name, property(method) if name in properties else method)
        methods.add(name)
        arguments.update(p.name for p in parameters)
    unknown = ((set(properties) | results.keys()) - methods) | (inputs.keys() - arguments)
    if unknown:
        raise ValueError(f"Unknown value class binding names: {sorted(unknown)}")
    return cls
