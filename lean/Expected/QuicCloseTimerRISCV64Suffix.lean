import Expected.QuicCloseTimerRISCV64Call

noncomputable section

namespace Quic.CloseTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)

def snapshot (p : Placement) (c : Call) : Word := mappedBytes (view p c.initial) c.clock 8

def finishMemory (p : Placement) (c : Call) (m : RAMMachine) (time : Word) : RAMMachine :=
  let m := patchWord m (p.physical (c.conn + closeOffset)) time
  let m := patchWord m (p.physical (c.conn + lossOffset)) (-1)
  patchWord m (p.physical (c.conn + pingOffset)) (-1)

def finalMemory (p : Placement) (c : Call) : RAMMachine :=
  finishMemory p c (throughCallMemory p c) (checkedDeadline (snapshot p c) (postPeriod p c))

def expectedMemory (p : Placement) (c : Call) : RAMMachine :=
  let inputs := ptoInputs p c
  let (_, timers) := reference (snapshot p c) inputs.smooth inputs.variance inputs.delay
  finishMemory p c (throughCallMemory p c) timers.closeAt

def plain (c : Call) (i : Nat) : Event := (relativeAddress c.base i, none, none)

def addTrace (c : Call) (i : Nat) : List Event := [plain c i, plain c (i + 2)]

def deadlineTrace (c : Call) (now : Word) (pto : Option Word) : List Event :=
  match pto with
  | none => [plain c 62]
  | some p =>
    addTrace c 38 ++
      match checkedAdd now p with
      | none => [plain c 62]
      | some once =>
        addTrace c 44 ++
          match checkedAdd once p with
          | none => [plain c 62]
          | some twice =>
            addTrace c 50 ++
              match checkedAdd twice p with
              | none => [plain c 62]
              | some thrice => [plain c 56, plain c 58] ++
                  (if thrice = -1 then [plain c 62] else [])

def loadsTrace (c : Call) : List Event :=
  let pc := relativeAddress c.base
  [(pc 30, some (slot c 4, 8), none), (pc 32, some (slot c 2, 8), none),
   (pc 34, some (c.clock, 8), none)]

def finishTrace (c : Call) : List Event :=
  let pc := relativeAddress c.base
  [(pc 64, some (slot c 1, 8), none), plain c 66, (pc 70, none, some (c.conn + closeOffset, 8)),
   plain c 74, plain c 76, (pc 80, none, some (c.conn + lossOffset, 8)), plain c 84,
   (pc 88, none, some (c.conn + pingOffset, 8)), plain c 92,
   (pc 94, some (slot c 0, 8), none), plain c 96, plain c 98]

def suffixTrace (p : Placement) (c : Call) : List Event :=
  [plain c 28] ++
  (match postPeriod p c with | none => [] | some _ => loadsTrace c) ++
  deadlineTrace c (snapshot p c) (postPeriod p c) ++ finishTrace c

def SuffixExpected : Prop :=
  ∀ p c s, Entry p c → Frame p c s → s.regs.get? .PC = some (continuation c) →
    s.regs.get? .x2 = some (frameBase c) → s.regs.get? .x10 = some (Quic.PTOPeriodUncapped.result (ptoInputs p c)).1 →
    s.mem = (throughCallMemory p c).mem →
    ∃ t, Fetched c.base s (suffixTrace p c) t ∧ Frame p c t ∧
      t.regs.get? .PC = some c.returnPC ∧ t.regs.get? .x1 = some c.returnPC ∧
      t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x10 = some 0 ∧
      t.mem = (finalMemory p c).mem ∧ (suffixTrace p c).length ≤ 25

def WholeExpected (base : Word) : Prop :=
  ∀ p c, c.base = base → Entry p c → LeafRAM p c →
    ∃ (ctx : PTOContext) (resumed final : RAMMachine),
      Fetched c.base c.initial (prefixTrace c) ctx.p.entry ∧
      Quic.PTOPeriodUncapped.RISCV64.FetchedFull (ptoBase c) ctx.p.entry (Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx) resumed ∧
      Fetched c.base resumed (suffixTrace p c) final ∧ Frame p c final ∧
      final.regs.get? .PC = some c.returnPC ∧ final.regs.get? .x1 = some c.returnPC ∧
      final.regs.get? .x2 = some c.stack ∧ final.regs.get? .x10 = some 0 ∧
      final.mem = (expectedMemory p c).mem ∧
      (prefixTrace c ++ Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx ++ suffixTrace p c).length ≤ 66

def LinuxExpected : Prop :=
  ∀ slide : Word,
    let loaded := Linked.sites .linuxRV
    let base := loaded.timer + slide
    base - 0x150 = loaded.pto + slide ∧ relativeAddress base 28 = loaded.continuation + slide ∧ WholeExpected base

end Quic.CloseTimer.RISCV64
