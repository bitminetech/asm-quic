import Expected.QuicSetLossTimerRFCX86_64Space
import Requirements.QuicSetLossTimer

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)

def spaceAddress (s : Cpu) : Val :=
  s.regs.rbx + s.mem.readSize .q (s.regs.rsp + 8)

/-- Read the selected space's loss deadline after the space leaf returns its offset. -/
def LossReadExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = lookupAt base false 21 → memoryImage base s.mem = image →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace = [(base + 48, some (s.regs.rsp + 8, 8), none), (base + 53, none, none),
        (base + 57, some (spaceAddress s + spaceLossOffset, 8), none)] ∧
      t.rip = base + 61 ∧ t.ms = none ∧
      t.regs = {s.regs with
        rax := spaceAddress s
        rcx := s.mem.readSize .q (spaceAddress s + spaceLossOffset)} ∧ t.mem = s.mem

def LossAdvanceExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = base + 61 → memoryImage base s.mem = image →
    canonical (base + 69) = true → canonical (base + 27) = true →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace = ([(base + 61, none, none), (base + 64, none, none)] ++
        (if s.regs.rcx.toNat < s.regs.r12.toNat then [(base + 66, none, none)] else []) ++
        [(base + 69, none, none), (base + 72, none, none), (base + 76, none, none)]) ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 27 else 78) ∧ t.ms = none ∧
      t.regs = {s.regs with rbp := s.regs.rbp + 1, r12 := earlier s.regs.rcx s.regs.r12} ∧ t.mem = s.mem

def LossTailExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = lookupAt base false 21 → memoryImage base s.mem = image →
    canonical (base + 69) = true → canonical (base + 27) = true →
    let loss := s.mem.readSize .q (spaceAddress s + spaceLossOffset)
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace.length = (if loss.toNat < s.regs.r12.toNat then 9 else 8) ∧
      t.rip = base + (if (s.regs.rbp + 1 : Val).toNat < 3 then 27 else 78) ∧ t.ms = none ∧
      t.regs = {s.regs with
        rax := spaceAddress s
        rcx := loss
        rbp := s.regs.rbp + 1
        r12 := earlier loss s.regs.r12} ∧ t.mem = s.mem

end Quic.SetLossTimer.RFC9002.X86_64
