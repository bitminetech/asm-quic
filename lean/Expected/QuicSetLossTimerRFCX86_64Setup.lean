import Expected.QuicSetLossTimerRFCX86_64Prologue

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event apart)

/-- Preserve the clock pointer, initialize the loss minimum, and start at the first space. -/
def SetupExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = base + 10 → memoryImage base s.mem = image →
    apart base image.length (s.regs.rsp + 16) 8 →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧
      trace = [(base + 10, none, none), (base + 13, none, some (s.regs.rsp + 16, 8)),
        (base + 18, none, none), (base + 25, none, none)] ∧
      t.rip = base + 27 ∧ t.ms = none ∧
      t.regs = {s.regs with rbx := s.regs.rdi, rbp := 0, r12 := -1} ∧
      t.mem = s.mem.writeSize .q (s.regs.rsp + 16) s.regs.rsi ∧ memoryImage base t.mem = image

def EnterLossScanExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = base → memoryImage base s.mem = image →
    apart base image.length (s.regs.rsp - 56) 56 →
    ∃ (trace : List Event) (t : Cpu), Fetched base s trace t ∧ trace.length = 9 ∧
      t.rip = base + 27 ∧ t.ms = none ∧
      t.regs = {s.regs with rsp := s.regs.rsp - 56, rbx := s.regs.rdi, rbp := 0, r12 := -1} ∧
      t.mem = ((prologueStores s).foldl (fun m (a, v) => m.writeSize .q a v) s.mem).writeSize .q
        (s.regs.rsp - 56 + 16) s.regs.rsi ∧ memoryImage base t.mem = image

end Quic.SetLossTimer.RFC9002.X86_64
