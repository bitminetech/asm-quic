import Expected.QuicSetLossTimerX86_64Execution

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (Event)
open Quic.PTOPeriod.X86_64 (ambient)

def terminalTrace (base : Val) (s : Cpu) : List Event :=
  [(base + 337, none, some (s.regs.rdi + lossTimerOffset, 8)), (base + 344, none, none),
    (base + 346, none, none), (base + 350, some (s.regs.rsp - 32, 8), none),
    (base + 352, some (s.regs.rsp - 24, 8), none), (base + 354, some (s.regs.rsp - 16, 8), none),
    (base + 355, some (s.regs.rsp - 8, 8), none), (base + 356, some (s.regs.rsp, 8), none)]

def CommitOrderExpected : Prop :=
  ∀ base s r w x, ExecutionEntry base s r w x →
    ∃ (before : List Event) (t : Cpu),
      AllFetched base s (before ++ terminalTrace base s) t ∧
      before.length ≤ 343 ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0 ∧
      t.mem.readSize .q (s.regs.rdi + lossTimerOffset) = choose (originalRecovery s)

end Quic.SetLossTimer.X86_64
