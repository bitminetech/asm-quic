import Expected.QuicConnCloseRISCV64

noncomputable section
namespace Quic.ConnClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)
open Quic.CloseTimer.RISCV64 (Placement Call LeafRAM view slot)

def timerAt (c : EntryCall) (m : RAMMachine) : Call := { c.timer with initial := m }

/-- Mapping and platform grants for the linked timer. The handoff and its argument registers
are established by the close prefix, independently of these grants. -/
structure TimerBoundary (p : Placement) (c : EntryCall) : Prop where
  placed : Quic.CloseTimer.RISCV64.Entry p (timerAt c (put c.timer.initial .PC c.timer.base))
  boundary : ∀ m, FrontFrame p c m → Quic.CloseTimer.RISCV64.Boundary p (timerAt c m)
  leaf : ∀ m, FrontFrame p c m → Nonempty (LeafRAM p (timerAt c m))

def timerState (p : Placement) (c : Call) : Quic.CloseTimer.RISCV64.BaselineState :=
  ⟨p, c, c.initial⟩

def TimerHistory (p : Placement) (c : Call) (trace : List Quic.CloseTimer.Registered.Event) (t : RAMMachine) : Prop :=
  ∃ (ctx : Quic.CloseTimer.RISCV64.PTOContext)
    (_ : Quic.PTOPeriodUncapped.RISCV64.OutputRAM ctx) (resumed : RAMMachine),
    Quic.CloseTimer.RISCV64.LeafArgs (timerState p c) ctx ∧
    Quic.CloseTimer.RISCV64.Fetched c.base c.initial (Quic.CloseTimer.RISCV64.prefixTrace c) ctx.p.entry ∧
    resumed.regs.get? .PC = some (Quic.CloseTimer.RISCV64.continuation c) ∧
    Quic.PTOPeriodUncapped.RISCV64.FetchedFull (Quic.CloseTimer.RISCV64.ptoBase c) ctx.p.entry
      (Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx) resumed ∧
    Quic.CloseTimer.RISCV64.Fetched c.base resumed (Quic.CloseTimer.RISCV64.suffixTrace p c) t ∧
    trace = Quic.CloseTimer.RISCV64.scheduleTrace (timerState p c) ctx

def scratch (c : EntryCall) : List (Word × Word) :=
  [(slot c.timer 0, c.timer.returnPC), (slot c.timer 1, c.timer.conn),
    (slot c.timer 2, c.timer.clock), (slot c.timer 3, 2)]

def scratchResult (p : Placement) (c : EntryCall) : List (Word × Word) :=
  ((Quic.PTOPeriodUncapped.result (Quic.CloseTimer.RISCV64.ptoInputs p c.timer)).2.toList.map
    fun period => (slot c.timer 4, period))

def expectedMemory (p : Placement) (c : EntryCall) : RAMMachine :=
  let read := fun a => mappedBytes (view p c.timer.initial) a 8
  let stores := (outcome read c.timer.conn c.timer.clock c.error c.reason).2
  if 3 ≤ (lifecycle p c).toNat then c.timer.initial
  else
    let beforeTimer := if priorReason p c = 0 then 4 else 3
    let timer := stores.drop beforeTimer
    let all := stores.take beforeTimer ++ scratch c ++ timer.take 1 ++ scratchResult p c ++ timer.drop 1
    all.foldl (fun s (a, v) => patchWord s (p.physical a) v) c.timer.initial

def Abi (p : Placement) (c : EntryCall) (t : RAMMachine) : Prop :=
  stateFrame p c t ∧ t.regs.get? .PC = some c.timer.returnPC ∧
    t.regs.get? .x1 = some c.timer.returnPC ∧ t.regs.get? .x2 = some c.timer.stack ∧
    t.regs.get? .x10 = some 0

def WholeExpected : Prop :=
  ∀ p c, Entry p c → TimerBoundary p c →
    ∃ middle t trace,
      Fetched c.base c.timer.initial (frontTrace p c) middle ∧ FrontFrame p c middle ∧
      (if 3 ≤ (lifecycle p c).toNat then t = middle ∧ trace = []
       else Quic.CloseTimer.RISCV64.Entry p (timerAt c middle) ∧
         middle.mem = (prefixMemory p c).mem ∧ TimerHistory p (timerAt c middle) trace t) ∧
      Abi p c t ∧ t.mem = (expectedMemory p c).mem ∧
      (frontTrace p c).length + trace.length ≤ 83

end Quic.ConnClose.RISCV64
