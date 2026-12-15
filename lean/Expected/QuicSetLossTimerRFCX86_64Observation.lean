import Expected.QuicSetLossTimerRFCX86_64CommitOrder

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event apart)
open Quic.PTOPeriod.X86_64 (ambient)

def extraNonvolatiles (s : Cpu) : Val × Val := (s.regs.r14, s.regs.r15)

def wordOnly (e : Event) : Prop :=
  (∀ loc, e.2.1 = some loc → loc.2 = 8) ∧
  (∀ loc, e.2.2 = some loc → loc.2 = 8)

def ObservationExpected : Prop :=
  ∀ base s trace t, AllFetched base s trace t →
    extraNonvolatiles t = extraNonvolatiles s ∧ ∀ e ∈ trace, wordOnly e

def ObservedExecutionExpected : Prop :=
  ∀ base s r w x, ExecutionEntry base s r w x →
    ∃ (before : List Event) (t : Cpu),
      let trace := before ++ terminalTrace base s
      AllFetched base s trace t ∧ before.length ≤ 362 ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      extraNonvolatiles t = extraNonvolatiles s ∧ ambient t = ambient s ∧
      t.mem.readSize .q (s.regs.rdi + lossTimerOffset) = choose (originalInputs s) ∧
      (∀ a, apart a 1 (timerStack s) 64 → apart a 1 (s.regs.rdi + lossTimerOffset) 8 →
        t.mem.read a = s.mem.read a) ∧
      (∀ e ∈ trace, wordOnly e)

end Quic.SetLossTimer.RFC9002.X86_64
