import Expected.QuicSetLossTimerRFCX86_64Execution

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)
open Quic.PTOPeriod.X86_64 (ambient)

def terminalTrace (base : Val) (s : Cpu) : List Event :=
  [(base + 422, none, some (s.regs.rdi + lossTimerOffset, 8)), (base + 429, none, none),
    (base + 431, none, none), (base + 435, some (s.regs.rsp - 32, 8), none),
    (base + 437, some (s.regs.rsp - 24, 8), none), (base + 439, some (s.regs.rsp - 16, 8), none),
    (base + 440, some (s.regs.rsp - 8, 8), none), (base + 441, some (s.regs.rsp, 8), none)]

def CommitOrderExpected : Prop :=
  ∀ base s r w x, ExecutionEntry base s r w x →
    ∃ (before : List Event) (t : Cpu),
      AllFetched base s (before ++ terminalTrace base s) t ∧
      before.length ≤ 362 ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0 ∧
      t.mem.readSize .q (s.regs.rdi + lossTimerOffset) = choose (originalInputs s)

end Quic.SetLossTimer.RFC9002.X86_64
