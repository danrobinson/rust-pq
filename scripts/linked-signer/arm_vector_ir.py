"""Narrow bitvector semantics missing from the pinned VEX engine, used on Apple arm64."""

from driver import c, require
from angr.engines.vex.claripy import irop


class ZeroHigh:
    """Retain the low bits of a vector and clear the indicated high bits."""

    _float = False

    def __init__(self, high):
        self.high = high

    def calculate(self, value):
        require(value.size() == 128, "wrong ZeroHI operand")
        return value[127-self.high:0].zero_extend(self.high)


for high in (64, 96):
    irop.operations.setdefault(f"Iop_ZeroHI{high}ofV128", ZeroHigh(high))


class ReverseBytes:
    """Reverse the bytes independently within each REV32 or REV64 group."""
    _float = False

    def __init__(self, width):
        self.width = width

    def calculate(self, value):
        require(value.size() == 128, "wrong byte-reversal operand")
        return c.Concat(*(word.reversed for word in value.chop(self.width)))


for width in (16, 32, 64):
    irop.operations.setdefault(f"Iop_Reverse8sIn{width}_x{128//width}", ReverseBytes(width))


class UnsignedLaneShift:
    """USHL uses the signed low byte of each count to shift an unsigned lane."""

    def __init__(self, width):
        self.width = width

    _float = False

    def calculate(self, value, shifts):
        require(value.size() == shifts.size() == 128, "wrong USHL width")
        result = []
        for word, count in zip(value.chop(self.width), shifts.chop(self.width)):
            count = c.simplify(count[7:0])
            require(count.concrete, "expected static USHL count")
            delta = (count.concrete_value ^ 128) - 128
            result.append(word << delta if delta >= 0 else c.LShR(word, -delta))
        return c.Concat(*result)


irop.operations.setdefault("Iop_Sh32Ux4", UnsignedLaneShift(32))
irop.operations.setdefault("Iop_Sh64Ux2", UnsignedLaneShift(64))


class NarrowUnsigned:
    """Narrow each lane by retaining its low half."""

    _float = False

    def __init__(self, width):
        self.width = width

    def calculate(self, value):
        require(value.size() == 128, "wrong narrow operand width")
        return c.Concat(
            *(lane[self.width // 2 - 1 : 0] for lane in value.chop(self.width))
        )


for width in (16, 32, 64):
    name = f"Iop_NarrowUn{width}to{width // 2}x{128 // width}"
    irop.operations.setdefault(name, NarrowUnsigned(width))


class SwapHalfwords:
    """REV32 .8H exchanges the two halfwords in each 32-bit group."""
    _float = False

    def calculate(self, value):
        require(value.size() == 128, "wrong halfword reversal width")
        return c.Concat(*(c.Concat(word[15:0], word[31:16]) for word in value.chop(32)))


irop.operations.setdefault("Iop_Reverse16sIn32_x4", SwapHalfwords())
