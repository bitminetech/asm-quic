import Expected.QuicCloseTimerBaseline
import Expected.QuicCloseTimerRISCV64Suffix

noncomputable section
namespace Quic.CloseTimer.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)

structure BaselineState where
  placement : Placement
  call : Call
  machine : RAMMachine

def publicView (s : BaselineState) : Registered.Public :=
  ⟨s.call.base, s.call.conn, s.call.clock, s.call.stack, s.call.returnPC,
    snapshot s.placement s.call, ptoInputs s.placement s.call⟩

def EntryAt (l : Registered.Load .linuxRV) (s : BaselineState) : Prop :=
  s.machine = s.call.initial ∧ Entry s.placement s.call ∧ Nonempty (LeafRAM s.placement s.call) ∧
    s.call.base = l.base ∧ s.call.returnPC = l.returnPC ∧ s.call.clock.toNat % 8 = 0 ∧
    Registered.LoadedCall l (fun a => mappedBytes (view s.placement s.machine) a 1) ∧
    mappedBytes (view s.placement s.machine) (relativeAddress l.base 100) 2 = 0x0013#16

def LeafArgs (s : BaselineState) (ctx : PTOContext) : Prop :=
  Quic.PTOPeriodUncapped.RISCV64.inputs ctx.toContext = ptoInputs s.placement s.call ∧
    ctx.p.base = ptoBase s.call ∧ ctx.p.conn = s.call.conn ∧ ctx.p.spacePtr = slot s.call 3 ∧
    ctx.p.outPtr = slot s.call 4 ∧ ctx.p.target = continuation s.call

def scheduleTrace (s : BaselineState) (ctx : PTOContext) : List Registered.Event :=
  (prefixTrace s.call ++ Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx ++ suffixTrace s.placement s.call).map Registered.embed

def schedule (s : BaselineState) (trace : List Registered.Event) : Prop :=
  ∃ ctx, LeafArgs s ctx ∧ trace = scheduleTrace s ctx

def fetched (s : BaselineState) (trace : List Registered.Event) (t : BaselineState) : Prop :=
  ∃ ctx resumed, Fetched s.call.base s.machine (prefixTrace s.call) ctx.p.entry ∧
    Quic.PTOPeriodUncapped.RISCV64.FetchedFull (ptoBase s.call) ctx.p.entry (Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx) resumed ∧
    Fetched s.call.base resumed (suffixTrace s.placement s.call) t.machine ∧ trace = scheduleTrace s ctx

def Abi (s t : BaselineState) : Prop :=
  Frame s.placement s.call t.machine ∧ t.machine.regs.get? .PC = some s.call.returnPC ∧
    t.machine.regs.get? .x1 = some s.call.returnPC ∧ t.machine.regs.get? .x2 = some s.call.stack ∧
    t.machine.regs.get? .x10 = some 0

def Calls (l : Registered.Load .linuxRV) (s : BaselineState) (trace : List Registered.Event)
    (t : BaselineState) : Prop :=
  ptoBase s.call = l.pto ∧ continuation s.call = l.continuation ∧
    ∃ (ctx : PTOContext) (_output : Quic.PTOPeriodUncapped.RISCV64.OutputRAM ctx) (resumed : RAMMachine),
      LeafArgs s ctx ∧ Fetched s.call.base s.machine (prefixTrace s.call) ctx.p.entry ∧
      resumed.regs.get? .PC = some l.continuation ∧
      Quic.PTOPeriodUncapped.RISCV64.FetchedFull l.pto ctx.p.entry (Quic.PTOPeriodUncapped.RISCV64.fullTrace ctx) resumed ∧
      Fetched s.call.base resumed (suffixTrace s.placement s.call) t.machine ∧ trace = scheduleTrace s ctx

def model : Registered.Target .linuxRV where
  State := BaselineState
  Memory := RAMMachine → Prop
  publicView := publicView
  image := bytes
  entry := EntryAt
  fetched := fetched
  schedule := schedule
  memory := fun s m => s.machine.mem = m.mem
  referenceMemory := fun s m => (expectedMemory s.placement s.call).mem = m.mem
  status := fun t => (t.machine.regs.get? .x10).getD 0
  pc := fun t => (t.machine.regs.get? .PC).getD 0
  abi := Abi
  calls := Calls
  noExternalEffect := fun s t => Frame s.placement s.call t.machine

def LinuxBaseline : Prop := Quic.Baseline.Equal (Registered.requirements .linuxRV model)

end Quic.CloseTimer.RISCV64
