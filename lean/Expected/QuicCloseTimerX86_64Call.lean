import Expected.QuicCloseTimerX86_64

namespace Quic.CloseTimer.X86_64
open X86

def throughCallMemory (base : Word) (s : Cpu) : Mem :=
  match (Quic.PTOPeriod.result (ptoInputs s)).2 with
  | some period => (preparedMemory base s).writeSize .q (stackBase s + 32) period
  | none => preparedMemory base s

/-- Trace and state after the actual nested call returns to the timer. -/
def ThroughCallExpected : Prop :=
  ∀ base s r w x, Entry base s r w x →
    ∃ (initial ret : Cpu) (trace : List Quic.PTOPeriod.Event),
      Fetched base s (prefixTrace base s) initial ∧
      Quic.PTOPeriod.X86_64.FetchedFull (ptoBase base) initial
        (Quic.PTOPeriod.X86_64.fullTrace (ptoBase base) initial) ret ∧
      trace = prefixTrace base s ++ Quic.PTOPeriod.X86_64.fullTrace (ptoBase base) initial ∧
      Quic.PTOPeriod.X86_64.inputs initial = ptoInputs s ∧
      ret.rip = continuation base ∧ ret.regs.rsp = stackBase s + 8 ∧ ret.ms = none ∧
      ret.regs.rax = (Quic.PTOPeriod.result (ptoInputs s)).1 ∧
      ret.mem = throughCallMemory base s ∧
      Quic.PTOPeriod.X86_64.nonvolatile ret = Quic.PTOPeriod.X86_64.nonvolatile s ∧
      Quic.PTOPeriod.X86_64.ambient ret = Quic.PTOPeriod.X86_64.ambient s ∧ trace.length ≤ 38

end Quic.CloseTimer.X86_64
