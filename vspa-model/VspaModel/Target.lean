import VspaModel.Target.Types
import VspaModel.Target.Data
import VspaModel.Target.Ip
import VspaModel.Target.IpCheck

namespace Vspa.Target

/-- **The data memory in half-words**: 32 KiB, 16 of the VCPU from address 0 and 16 of the IPPU behind them. The end is the chip's
description, not a measurement: the ISS takes addresses up to half-word 0x4EEFE and does not show it (docs/MACHINE.md). That the VCPU reaches both parts was seen on one
board, 2026-12-23: the words at bytes 0x3FFC, 0x4000 and 0x7FFC can be read and written, and each is a word of its own. -/
def dataHalves : Nat := 0x4000

/-- **The bits that a step leaves in an address register and that a write leaves in `sp`**, the others are 0: 19 on one board. Steps, 2026-12-23: `add a, a, n` with 76 start
values. `sp`, 2026-12-24: `mv sp, g` and `add sp, n`. Three equal runs each. The ISS leaves 20 in both (docs/MACHINE.md). `mv a, g` keeps all 32. -/
def addrBits : Nat := 19

end Vspa.Target
