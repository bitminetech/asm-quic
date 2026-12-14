import Expected.QuicSetLossTimerRFCX86_64Deadline

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86

def ClockLoadExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = statusAt base true 19 → memoryImage base s.mem = image →
    ∃ t, Fetched base s [(base + 396, some (s.regs.rsp + 16, 8), none)] t ∧
      t.rip = base + 401 ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs = {s.regs with rcx := s.mem.readSize .q (s.regs.rsp + 16)}

def AntiCommitExpected : Prop :=
  ∀ (base : Val) (s : Cpu),
    s.ms = none → s.rip = clampAt base true 15 → memoryImage base s.mem = image →
    ∃ t, Fetched base s [(base + 419, none, none)] t ∧ t.rip = base + 422 ∧
      t.ms = none ∧ t.mem = s.mem ∧ t.regs = {s.regs with r12 := s.regs.rax}

end Quic.SetLossTimer.RFC9002.X86_64
