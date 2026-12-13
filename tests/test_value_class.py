import inspect
from concurrent.futures import ThreadPoolExecutor
from dataclasses import FrozenInstanceError, replace

import pytest


def test_value_class_from_lean_registry(example_lib):
    Point = example_lib.value_class("py_make_point", properties=("pointNormSq",))
    p = Point(y=4, x=3)
    assert p.pointNormSq == 25
    assert p.dot(other=Point(1, 2)) == 11
    assert list(inspect.signature(p.dot).parameters) == ["other"]
    assert replace(p) == p
    with pytest.raises(FrozenInstanceError):
        p.x = 0
    with pytest.raises(TypeError):
        p.dot(p, other=p)
    with pytest.raises(TypeError, match="Expected Point"):
        p.dot(1)
    with ThreadPoolExecutor(max_workers=1) as pool:
        assert pool.submit(p.dot, p).result() == 25


def test_value_class_constructor_and_result_conversion(example_lib):
    def coords(parts: list, y=4):
        return parts[0], y

    Point = example_lib.value_class("py_make_point", prepare=coords, results={"pointNormSq": str})
    parts = [3]
    point = Point(parts)
    assert point.pointNormSq() == "25"
    parts[0] = 0
    assert point.pointNormSq() == "16"
    with pytest.raises(ValueError, match="takes arguments"):
        example_lib.value_class("py_make_point", properties=("dot",))
    with pytest.raises(ValueError, match="missing"):
        example_lib.value_class("py_make_point", results={"missing": str})
