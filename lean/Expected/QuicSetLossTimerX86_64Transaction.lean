import Expected.QuicSetLossTimerX86_64Observation

namespace Quic.SetLossTimer.X86_64
open X86
open Quic.PTOPeriod (Event apart)
open Quic.PTOPeriod.X86_64 (ambient)

def TimerTransactionExpected : Prop :=
  ∀ base s r w x, ExecutionEntry base s r w x →
    ∀ (_permission : BufferLease s.regs.rdi s.regs.rsi),
    let timer := s.regs.rdi + lossTimerOffset
    let value := (reference (originalRecovery s)).2
    ∃ (before : List Event) (prior : Mem) (t : Cpu),
      let trace := before ++ terminalTrace base s
      AllFetched base s trace t ∧ before.length ≤ 343 ∧
      t.mem = prior.writeSize .q timer value ∧ t.mem.readSize .q timer = value ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.regs.rax = (reference (originalRecovery s)).1 ∧
      t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 ∧ extraNonvolatiles t = extraNonvolatiles s ∧ ambient t = ambient s ∧
      (∀ e ∈ trace, wordOnly e) ∧
      (∀ a, apart a 1 (timerStack s) 64 → prior.read a = s.mem.read a) ∧
      (∀ a, apart a 1 (timerStack s) 64 → apart a 1 timer 8 → t.mem.read a = s.mem.read a) ∧
      (∀ i < 8, prior.read (timer + BitVec.ofNat 64 i) = s.mem.read (timer + BitVec.ofNat 64 i)) ∧
      (∀ i < 8, t.mem.read (s.regs.rsi + BitVec.ofNat 64 i) =
        s.mem.read (s.regs.rsi + BitVec.ofNat 64 i))

end Quic.SetLossTimer.X86_64
