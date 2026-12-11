import Expected.QuicTPIntX86_64StagingFlow

namespace Quic.TPInt.X86_64

open X86

/-- Public inputs to the control-flow observation, with the operand widths
    released independently of the integer contents. -/
structure PublicEquivalent (s t : Cpu) : Prop where
  stack : s.regs.rsp = t.regs.rsp
  idPointer : s.regs.rdi = t.regs.rdi
  valuePointer : s.regs.rsi = t.regs.rsi
  capacityPointer : s.regs.rdx = t.regs.rdx
  resultPointer : s.regs.rcx = t.regs.rcx
  continuation : s.mem.readSize .q s.regs.rsp = t.mem.readSize .q t.regs.rsp
  capacity : s.mem.readSize .q s.regs.rdx = t.mem.readSize .q t.regs.rdx
  idWidth : Quic.Vput.widthClass (s.mem.readSize .q s.regs.rdi) =
    Quic.Vput.widthClass (t.mem.readSize .q t.regs.rdi)
  valueWidth : Quic.Vput.widthClass (s.mem.readSize .q s.regs.rsi) =
    Quic.Vput.widthClass (t.mem.readSize .q t.regs.rsi)

def ControlExpected : Prop :=
  ∀ base s t (es : CallEntry base s) (et : CallEntry base t), PublicEquivalent s t →
    ∀ a b ps pt, CallControl base s a (expectedWire s es) ps →
      CallControl base t b (expectedWire t et) pt → ps = pt

end Quic.TPInt.X86_64
