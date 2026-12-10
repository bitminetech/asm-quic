import Models.QuicGet24RISCV64
import Models.RISCV64WordRAM

noncomputable section
namespace Quic.Get24.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Arguments used to describe the successful instruction-by-instruction state. -/
structure CallState where
  entry : RAMMachine
  pc : BitVec 64
  a : BitVec 8
  b : BitVec 8
  c : BitVec 8
  physical : BitVec 64
  target : BitVec 64

def advance (s : RAMMachine) (pc : BitVec 64) (reg : Register) (value : RegisterType reg) : RAMMachine :=
  put (put (put s .nextPC pc) reg value) .PC pc

def call1 (p : CallState) := advance p.entry (p.pc + 4) .x5 (p.a.zeroExtend 64)
def call2 (p : CallState) := advance (call1 p) (p.pc + 8) .x6 (p.b.zeroExtend 64)
def call3 (p : CallState) := advance (call2 p) (p.pc + 12) .x7 (p.c.zeroExtend 64)
def call4 (p : CallState) := advance (call3 p) (p.pc + 14) .x5 (p.a.zeroExtend 64 <<< 16)
def call5 (p : CallState) := advance (call4 p) (p.pc + 16) .x6 (p.b.zeroExtend 64 <<< 8)
def call6 (p : CallState) := advance (call5 p) (p.pc + 20) .x5
  ((p.a.zeroExtend 64 <<< 16) ||| (p.b.zeroExtend 64 <<< 8))
def value (p : CallState) : BitVec 64 :=
  ((p.a.zeroExtend 64 <<< 16) ||| (p.b.zeroExtend 64 <<< 8)) ||| p.c.zeroExtend 64
def call7 (p : CallState) := advance (call6 p) (p.pc + 24) .x5 (value p)
def call8 (p : CallState) := put (Quic.RISCV64.WordRAM.patchWord
  (put (call7 p) .nextPC (p.pc + 28)) p.physical (value p)) .PC (p.pc + 28)
def call9 (p : CallState) := advance (call8 p) (p.pc + 30) .x10 0
def call10 (p : CallState) := put (put (put (call9 p) .nextPC (p.pc + 32))
  .nextPC p.target) .PC p.target

end Quic.Get24.RISCV64
