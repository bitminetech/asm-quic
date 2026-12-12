import Expected.QuicIdleResetRISCV64Active
import Expected.QuicIdleResetRISCV64Finish

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event apart connectionSize)

def localTrace (c : Invocation) : List Event :=
  enterTrace c ++ inputTrace c ++ thresholdTrace c 8 ++ convertTrace c (inputs c).peerMs ++
    chooseTrace c (inputs c).localUs (convertedPeer (inputs c).peerMs) ++ callTrace c

def LeafArgs (c : Invocation) (ctx : PTOContext) : Prop :=
  ctx.p.base = ptoBase c ∧ ctx.p.target = continuation c ∧ ctx.p.conn = c.conn ∧
  ctx.p.spacePtr = slot c 5 ∧ ctx.p.outPtr = slot c 6 ∧
  Quic.PTOPeriodUncapped.RISCV64.inputs ctx.toContext = ptoInputs c

def disabledTrace (c : Invocation) : List Event :=
  localTrace c ++ [plain c 188] ++ finishTrace c

def activeTail (c : Invocation) : List Event :=
  activeTrace c (ptoResult c) ++ finishTrace c

def invocationTrace (c : Invocation) (ctx : PTOContext) : List Event :=
  localTrace c ++ Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx ++ activeTail c

def schedule (c : Invocation) (trace : List Event) : Prop :=
  if waitWord c = 0 then trace = disabledTrace c
  else ∃ ctx, LeafArgs c ctx ∧ trace = invocationTrace c ctx

def nested (c : Invocation) (trace : List Event) (t : RAMMachine) : Prop :=
  ∃ (ctx : PTOContext) (resumed : RAMMachine), LeafArgs c ctx ∧
    Fetched c.initial (localTrace c) ctx.p.entry ∧ CalleeArgs c ctx.p.entry ∧
    Quic.PTOPeriodUncapped.RISCV64.FetchedFull (ptoBase c) ctx.p.entry
      (Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx) resumed ∧
    resumed.regs.get? .PC = some (continuation c) ∧
    Fetched resumed (activeTail c) t ∧ trace = invocationTrace c ctx

def invocationFetched (c : Invocation) (trace : List Event) (t : RAMMachine) : Prop :=
  if waitWord c = 0 then Fetched c.initial (disabledTrace c) t ∧ trace = disabledTrace c
  else nested c trace t

def preTimerMemory (c : Invocation) : RAMMachine :=
  if waitWord c = 0 then spilled c else calleeMemory c (callMemory c (spilled c))

def referenceMemory (c : Invocation) : RAMMachine :=
  timerMemory c (preTimerMemory c) (idleDeadline (inputs c)) (pingDeadline (inputs c))

def ABI (c : Invocation) (t : RAMMachine) : Prop :=
  Frame c t ∧ t.regs.get? .PC = some c.returnPC ∧ t.regs.get? .x1 = some c.returnPC ∧
  t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x10 = some 0

def CoreExpected : Prop :=
  ∀ c, Entry c → LeafRAM c → apart c.conn connectionSize (frameBase c) 64 →
    ∃ t trace, schedule c trace ∧ invocationFetched c trace t ∧
      t.mem = (referenceMemory c).mem ∧ ABI c t ∧ trace.length ≤ 110

end Quic.IdleReset.RISCV64
