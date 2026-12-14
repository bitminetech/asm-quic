import Expected.QuicSetLossTimerRFCX86_64DispatchSchedule
import Expected.QuicSetLossTimerRFCX86_64Observation

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event apart)
open Quic.PTOPeriod.X86_64 (address ambient)

def startSchedule (base sp : Val) : List Event :=
  [(base, none, some (sp - 8, 8)), (base + 1, none, some (sp - 16, 8)),
    (base + 2, none, some (sp - 24, 8)), (base + 4, none, some (sp - 32, 8)),
    (base + 6, none, none), (base + 10, none, none), (base + 13, none, some (sp - 56 + 16, 8)),
    (base + 18, none, none), (base + 25, none, none)]

def entrySchedule (base : Val) (s : Cpu) : List Event :=
  let loss := fun i => s.mem.readSize .q (lossSlot s.regs.rdi i)
  startSchedule base s.regs.rsp ++
    publicLossScan base (s.regs.rsp - 56) s.regs.rdi (loss 0) (loss 1) (loss 2)

def dispatchView (s : Cpu) : Cpu :=
  {entryWorkspace s with regs := {(entryWorkspace s).regs with r12 := initialLoss s}}

def bodySchedule (base : Val) (s : Cpu) : List Event :=
  entrySchedule base s ++ dispatchSchedule base (dispatchView s)

def timerSchedule (base : Val) (s : Cpu) : List Event :=
  bodySchedule base s ++ terminalTrace base s

def ScheduleExpected : Prop :=
  ∀ base s r w x, ExecutionEntry base s r w x →
    ∃ t, AllFetched base s (timerSchedule base s) t ∧ (bodySchedule base s).length ≤ 362 ∧
      (timerSchedule base s).length ≤ 370 ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ extraNonvolatiles t = extraNonvolatiles s ∧
      ambient t = ambient s ∧ t.mem.readSize .q (s.regs.rdi + lossTimerOffset) = choose (originalInputs s) ∧
      (∀ a, apart a 1 (timerStack s) 64 → apart a 1 (s.regs.rdi + lossTimerOffset) 8 → t.mem.read a = s.mem.read a) ∧
      (∀ event ∈ timerSchedule base s, wordOnly event) ∧
      (∃ before : Mem, t.mem = before.writeSize .q (s.regs.rdi + lossTimerOffset) (choose (originalInputs s)) ∧
        ∀ a, apart a 1 (timerStack s) 64 → before.read a = s.mem.read a)

end Quic.SetLossTimer.RFC9002.X86_64
