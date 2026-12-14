import Expected.QuicPTOPeriodUncappedX86_64Equal
import Expected.QuicSetLossTimerRFCX86_64LossGate

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (apart Event)

def periodStart (anti : Bool) : Nat := if anti then 351 else 225
def periodStore (anti : Bool) : Nat := if anti then 8 else 6

def periodAt (base : Val) (anti : Bool) (offset : Nat) : Val :=
  base + BitVec.ofNat 64 (periodStart anti + offset)

def ptoBase (base : Val) : Val := base + Artifact.calleeOffset .linuxX86 .pto

def periodContinuation (base : Val) (anti : Bool) : Val :=
  periodAt base anti (periodStore anti + 18)

def callIndex (anti : Bool) (s : Cpu) : Val := if anti then 0 else s.regs.rbp

def PeriodCallExpected : Prop :=
  ∀ (base : Val) (anti : Bool) (s : Cpu),
    s.ms = none → s.rip = periodAt base anti 0 → memoryImage base s.mem = image →
    apart base image.length (s.regs.rsp - 8) 16 →
    canonical (ptoBase base) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace = [(periodAt base anti 0, none, none), (periodAt base anti 3, none, none),
        (periodAt base anti (periodStore anti), none, some (s.regs.rsp, 8)),
        (periodAt base anti (periodStore anti + 4), none, none),
        (periodAt base anti (periodStore anti + 8), none, none),
        (periodAt base anti (periodStore anti + 13), none, some (s.regs.rsp - 8, 8))] ∧
      t.rip = ptoBase base ∧ t.ms = none ∧ t.regs = {s.regs with
        rsp := s.regs.rsp - 8
        rdi := s.regs.rbx
        rsi := s.regs.rsp
        rdx := s.regs.rsp + 8} ∧
      t.mem = (s.mem.writeSize .q s.regs.rsp (callIndex anti s)).writeSize .q
        (s.regs.rsp - 8) (periodContinuation base anti) ∧ memoryImage base t.mem = image

end Quic.SetLossTimer.RFC9002.X86_64
