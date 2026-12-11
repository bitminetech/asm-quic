import Expected.QuicConnCloseRISCV64Whole
import Expected.QuicConnCloseBaseline

noncomputable section
namespace Quic.ConnClose.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)
open Quic.CloseTimer.RISCV64 (view Placement)
open Linked (Load LoadedCall)

structure State where
  placement : Placement
  call : EntryCall
  machine : RAMMachine

def publicView (s : State) : Registered.Public :=
  ⟨s.call.base, Quic.CloseTimer.RISCV64.publicView (timerState s.placement s.call.timer),
    s.call.error, s.call.reason, lifecycle s.placement s.call,
    decide (priorReason s.placement s.call = 0#64)⟩

def EntryAt (l : Load .linuxRV) (s : State) : Prop :=
  s.machine = s.call.timer.initial ∧ Entry s.placement s.call ∧ TimerBoundary s.placement s.call ∧
    s.call.base = l.base ∧ s.call.timer.returnPC = l.returnPC ∧
    LoadedCall l (fun a => mappedBytes (view s.placement s.machine) a 1)

def front (s : State) : List Registered.Event :=
  (frontTrace s.placement s.call).map Registered.embed

def schedule (s : State) (trace : List Registered.Event) : Prop :=
  ∃ tail, trace = front s ++ tail ∧
    if 3 ≤ (lifecycle s.placement s.call).toNat then tail = []
    else Quic.CloseTimer.RISCV64.schedule (timerState s.placement s.call.timer) tail

def fetched (_l : Load .linuxRV) (s : State) (trace : List Registered.Event) (t : State) : Prop :=
  ∃ middle tail, Fetched s.call.base s.machine (frontTrace s.placement s.call) middle ∧
    trace = front s ++ tail ∧
    if 3 ≤ (lifecycle s.placement s.call).toNat then t.machine = middle ∧ tail = []
    else TimerHistory s.placement (timerAt s.call middle) tail t.machine

def calls (l : Load .linuxRV) (s : State) (trace : List Registered.Event) (t : State) : Prop :=
  s.call.timer.base = l.timer ∧ relativeAddress s.call.timer.base 24 = l.timerCall ∧
  Quic.CloseTimer.RISCV64.ptoBase s.call.timer = l.pto ∧
  Quic.CloseTimer.RISCV64.continuation s.call.timer = l.timerCall + 4 ∧
  ∃ middle tail, Fetched s.call.base s.machine (frontTrace s.placement s.call) middle ∧
    trace = front s ++ tail ∧
    if 3 ≤ (lifecycle s.placement s.call).toNat then t.machine = middle ∧ tail = []
    else Quic.CloseTimer.RISCV64.Entry s.placement (timerAt s.call middle) ∧
      middle.regs.get? .x1 = some l.returnPC ∧ TimerHistory s.placement (timerAt s.call middle) tail t.machine

def model : Registered.Target .linuxRV where
  State := State
  Memory := RAMMachine → Prop
  image := bytes
  publicView := publicView
  entry := EntryAt
  fetched := fetched
  schedule := schedule
  memory := fun s m => s.machine.mem = m.mem
  referenceStatus := fun s =>
    (outcome (fun a => mappedBytes (view s.placement s.call.timer.initial) a 8)
      s.call.timer.conn s.call.timer.clock s.call.error s.call.reason).1
  referenceMemory := fun s m => (expectedMemory s.placement s.call).mem = m.mem
  status := fun t => (t.machine.regs.get? .x10).getD 0
  pc := fun t => (t.machine.regs.get? .PC).getD 0
  abi := fun s t => Abi s.placement s.call t.machine
  calls := calls
  noExternalEffect := fun s t => stateFrame s.placement s.call t.machine

def LinuxBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .linuxRV model)

end Quic.ConnClose.RISCV64
