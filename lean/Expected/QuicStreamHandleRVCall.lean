import Expected.QuicStreamHandleRV
import Reference.QuicStreamHandle

noncomputable section

namespace Quic.StreamHandle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract
open Quic.Baseline (Region Equal)
open Quic.Handle.Registered (Input StateLayout TraceEvent)
open Quic.Handle.RISCV64 (CallState offsets imageHalf)

set_option maxRecDepth 1000000
set_option maxHeartbeats 7000000
set_option genSizeOf false

@[irreducible] def snapshot (c : Call) (p : LinuxMapping) (s : RAMMachine) : LinuxMapping :=
  ⟨fun a => (s.mem[(c.physical a).toNat]?).getD 0, p.executable, p.readable⟩

def table (c : Call) : Address := c.state + 928

@[irreducible] def outerInput (c : Call) (p : LinuxMapping) : Input :=
  let m := snapshot c p c.initial
  ⟨mappedBytes m (table c) 8, 352, c.stream - c.state, mappedBytes m c.stream 4⟩

def nestedState (c : Call) (p : LinuxMapping) : CallState :=
  ⟨stage c 11, c.base - 320, c.state, table c, frame c + 8, frame c, c.output,
    c.physical c.output, (outerInput c p).table, 352, c.stream - c.state,
    (outerInput c p).generation, site c 11⟩

structure NestedPlatform (p : CallState) where
  mapping : LinuxMapping
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : StableOrdinaryRAM p.entry mapping footprint scope
  wordPlatform : StableWordRAM p.entry footprint
  separate : ∀ i, i < 8 → ¬ footprint (p.physical + BitVec.ofNat 64 i).toNat
  targetAligned : Sail.BitVec.access p.target 0 = 0#1
  misa : p.entry.regs.get? .misa = some 0x800000000014112d#64
  supervisor : p.entry.regs.get? .senvcfg = some 0#64
  machine : p.entry.regs.get? .menvcfg = some 0#64
  privilege : p.entry.regs.get? .cur_privilege = some .User
  mstatus : ∃ status : Address, p.entry.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  mode : ∃ m, (translationMode .User).run p.entry = .ok m p.entry
  tableAligned : p.tablePtr.toNat % 8 = 0
  tableExtent : (Region.mk p.tablePtr 8).Valid
  tableReadable : ∀ i, i < 8 → mapping.readable (p.tablePtr + BitVec.ofNat 64 i)
  outputApartTable : (Region.mk p.output 8).Disjoint ⟨p.tablePtr, 8⟩
  strideAligned : p.stridePtr.toNat % 8 = 0
  strideExtent : (Region.mk p.stridePtr 8).Valid
  strideReadable : ∀ i, i < 8 → mapping.readable (p.stridePtr + BitVec.ofNat 64 i)
  outputApartStride : (Region.mk p.output 8).Disjoint ⟨p.stridePtr, 8⟩
  slotAligned : p.slotPtr.toNat % 8 = 0
  slotExtent : (Region.mk p.slotPtr 8).Valid
  slotReadable : ∀ i, i < 8 → mapping.readable (p.slotPtr + BitVec.ofNat 64 i)
  outputApartSlot : (Region.mk p.output 8).Disjoint ⟨p.slotPtr, 8⟩
  generationAligned : p.generationPtr.toNat % 4 = 0
  generationExtent : (Region.mk p.generationPtr 4).Valid
  generationReadable : ∀ i, i < 4 → mapping.readable (p.generationPtr + BitVec.ofNat 64 i)
  outputApartGeneration : (Region.mk p.output 8).Disjoint ⟨p.generationPtr, 4⟩
  outputAligned : p.output.toNat % 8 = 0
  outputExtent : (Region.mk p.output 8).Valid
  codeExtent : (Region.mk p.pc 80).Valid
  codeExecutable : ∀ i, i < 80 → mapping.executable (p.pc + BitVec.ofNat 64 i)
  outputCode : (Region.mk p.output 8).Disjoint ⟨p.pc, 80⟩
  codeAligned : ∀ i, i ∈ offsets → Sail.BitVec.access (p.pc + BitVec.ofNat 64 i) 0 = 0#1
  codeScope : ∀ i, i ∈ offsets →
    scope (p.pc + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    scope (p.pc + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    scope ((p.pc + BitVec.ofNat 64 i) + 2) 2 (.InstructionFetch ())
  code : ∀ i, i ∈ offsets → InitialFetchGranules mapping p.entry (p.pc + BitVec.ofNat 64 i)
    (imageHalf i) (imageHalf (i+2))
  tableScope : scope p.tablePtr 8 (.Load .Data)
  tableLoad : OrdinaryRead mapping p.entry p.tablePtr 8 (.Load .Data)
  tableUnmasked : (transform_effective_address (.Virtaddr p.tablePtr) (.Load .Data)).run p.entry =
    .ok (.Virtaddr p.tablePtr) p.entry
  table : p.table = mappedBytes mapping p.tablePtr 8
  strideScope : scope p.stridePtr 8 (.Load .Data)
  strideLoad : OrdinaryRead mapping p.entry p.stridePtr 8 (.Load .Data)
  strideUnmasked : (transform_effective_address (.Virtaddr p.stridePtr) (.Load .Data)).run p.entry =
    .ok (.Virtaddr p.stridePtr) p.entry
  stride : p.stride = mappedBytes mapping p.stridePtr 8
  slotScope : scope p.slotPtr 8 (.Load .Data)
  slotLoad : OrdinaryRead mapping p.entry p.slotPtr 8 (.Load .Data)
  slotUnmasked : (transform_effective_address (.Virtaddr p.slotPtr) (.Load .Data)).run p.entry =
    .ok (.Virtaddr p.slotPtr) p.entry
  slot : p.slot = mappedBytes mapping p.slotPtr 8
  generationScope : scope p.generationPtr 4 (.Load .Data)
  generationLoad : OrdinaryRead mapping p.entry p.generationPtr 4 (.Load .Data)
  generationUnmasked : (transform_effective_address (.Virtaddr p.generationPtr) (.Load .Data)).run p.entry =
    .ok (.Virtaddr p.generationPtr) p.entry
  generation : p.generation = mappedBytes mapping p.generationPtr 4
  output : OrdinaryWordWrite p.entry p.output p.physical

structure FinishPlatform (c : Call) (nested : RAMMachine) (mapping : LinuxMapping) : Prop where
  codeGrant : ∀ i < 3, InitialFetchGranules mapping (finishStage c nested i)
    (site c (11 + i)) (lowHalf (11 + i)) (highHalf (11 + i))
  codeAligned : ∀ i < 3, Sail.BitVec.access (site c (11 + i)) 0 = 0#1
  landingDisabled : ∀ i < 3, (currentlyEnabled .Ext_Zicfilp).run (finishStage c nested i) =
    .ok false (finishStage c nested i)
  compressedEnabled : ∀ i < 3, (currentlyEnabled .Ext_Zca).run (finishStage c nested i) =
    .ok true (finishStage c nested i)
  returnAligned : Sail.BitVec.access c.continuation 0 = 0#1
  returnLandingDisabled : (currentlyEnabled .Ext_Zicfilp).run (beforeFinishEffect c nested 2) =
    .ok false (beforeFinishEffect c nested 2)
  returnCompressedEnabled : (currentlyEnabled .Ext_Zca).run (beforeFinishEffect c nested 2) =
    .ok true (beforeFinishEffect c nested 2)
  linkRead : OrdinaryRead mapping (beforeFinishEffect c nested 0) (frame c + 24) 8 (.Load .Data)
  linkUnmasked : (transform_effective_address (.Virtaddr (frame c + 24)) (.Load .Data)).run
    (beforeFinishEffect c nested 0) = .ok (.Virtaddr (frame c + 24)) (beforeFinishEffect c nested 0)
  linkValue : mappedBytes mapping (frame c + 24) 8 = c.continuation
  mstatus : ∃ bits : Address, (beforeFinishEffect c nested 0).regs.get? .mstatus = some bits ∧
    _get_Mstatus_MPRV bits = 0#1
  user : (beforeFinishEffect c nested 0).regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (translationMode .User).run (beforeFinishEffect c nested 0) =
    .ok mode (beforeFinishEffect c nested 0)

def outputWord (c : Call) (p : LinuxMapping) : Address :=
  let i := outerInput c p
  Quic.StreamHandle.result i.table i.slot i.generation

@[irreducible] def savedMachine (c : Call) : RAMMachine :=
  let a := patchWord c.initial (c.physical (frame c + 24#64)) c.continuation
  let b := patchWord a (c.physical (frame c)) (c.stream - c.state)
  patchWord b (c.physical (frame c + 8#64)) 352

@[irreducible] def afterMemory (c : Call) (p : LinuxMapping) :=
  (patchWord (savedMachine c) (c.physical c.output) (outputWord c p)).mem

structure Entry (outer inner : Load .linuxRV) (c : Call) where
  mapping : LinuxMapping
  prologue : SetupEntry c mapping
  callState : CallState
  nested : NestedPlatform callState
  nestedShape : callState = nestedState c mapping
  nestedMapping : nested.mapping = snapshot c mapping (stage c 11)
  suffix : ∀ last : RAMMachine, last.mem = afterMemory c mapping →
    (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x5 → r ≠ .x6 →
      r ≠ .x7 → r ≠ .x15 → last.regs.get? r = (stage c 11).regs.get? r) →
    FinishPlatform c last (snapshot c mapping last)
  caller : Linked.Mounted .linuxRV outer (snapshot c mapping c.initial).byteAt
    (fun a n => ∀ i < n, mapping.executable (a + BitVec.ofNat 64 i))
  base : c.base = outer.actualEntry
  continuation : c.continuation = outer.actualCall + 4
  nestedEntry : inner.linkedEntry = Linked.calleeEntry .linuxRV
  nestedCall : inner.linkedCall = Linked.entry .linuxRV + BitVec.ofNat 64 (Linked.calleeCall .linuxRV)
  nestedSlide : inner.slide = outer.slide
  nestedActualEntry : inner.actualEntry = c.base - 320
  nestedActualCall : inner.actualCall = site c 10
  alignNested : (c.base - 320).toNat % 4 = 0
  layout : StateLayout (outerInput c mapping) c.state (table c) c.output

def CallTrace (inner : Load .linuxRV) (c : Call) : List TraceEvent :=
  setupTrace c ++ Quic.Handle.Registered.trace .linuxRV
    ⟨inner.actualEntry, table c, frame c + 8, frame c, c.stream, c.output,
      frame c, site c 11, true⟩ ++ finishTrace c

structure CalleeInterface (outer inner : Load .linuxRV) (c : Call) (e : Entry outer inner c) where
  first : Quic.Handle.RISCV64.State
  start : first.machine = stage c 11
  context : first.context.p = nestedState c e.mapping
  mapping : first.context.mapping = e.nested.mapping

def Invocation (inner : Load .linuxRV) (c : Call)
    (first : Quic.Handle.RISCV64.State) (events : List TraceEvent) (final : RAMMachine) : Prop :=
  ∃ last : Quic.Handle.RISCV64.State, ∃ es,
    (Quic.Handle.RISCV64.retireSteps 11).run c.initial = .ok true first.machine ∧
    Quic.Handle.RISCV64.registered.fetched inner first es last ∧
    (Quic.Handle.RISCV64.retireSteps 3).run last.machine = .ok true final ∧
    events = observedSetup c ++ es ++ observedFinish c last.machine

def Correct (outer inner : Load .linuxRV) (c : Call) (e : Entry outer inner c)
    (events : List TraceEvent) (t : RAMMachine) : Prop :=
  events = CallTrace inner c ∧ t.regs.get? .x10 = some 0 ∧
  t.regs.get? .PC = some (outer.actualCall + 4) ∧ t.regs.get? .x1 = some c.continuation ∧
  t.regs.get? .x2 = some c.stack ∧
  t.mem = afterMemory c e.mapping ∧
  (∀ i < 8, t.mem[(c.physical c.output + BitVec.ofNat 64 i).toNat]? =
    some (((outputWord c e.mapping) >>> (8 * i)).setWidth 8)) ∧
  (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 →
    r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
    t.regs.get? r = c.initial.regs.get? r) ∧
  (∀ a, (∀ i < 8, a ≠ (c.physical c.output + BitVec.ofNat 64 i).toNat) →
    (∀ off ∈ [0, 8, 24], ∀ i < 8, a ≠ (c.physical (frame c + BitVec.ofNat 64 off) + BitVec.ofNat 64 i).toNat) →
    t.mem[a]? = c.initial.mem[a]?)

def CompleteExpected : Prop :=
  ∀ outer inner c (e : Entry outer inner c), ∃ call : CalleeInterface outer inner c e,
    (∃ t, Invocation inner c call.first (CallTrace inner c) t) ∧
    ∀ es t, Invocation inner c call.first es t → Correct outer inner c e es t


def All (p : ∀ (outer inner : Load .linuxRV) (c : Call),
    Entry outer inner c → List TraceEvent → RAMMachine → Prop) : Prop :=
  ∀ outer inner c (e : Entry outer inner c) (call : CalleeInterface outer inner c e) es t,
    Invocation inner c call.first es t → p outer inner c e es t

def Output (c : Call) (p : LinuxMapping) (t : RAMMachine) : Prop :=
  ∀ i < 8, t.mem[(c.physical c.output + BitVec.ofNat 64 i).toNat]? =
    some (((outputWord c p) >>> (8 * i)).setWidth 8)

def Effects (c : Call) (t : RAMMachine) : Prop :=
  ∀ a, (∀ i < 8, a ≠ (c.physical c.output + BitVec.ofNat 64 i).toNat) →
    (∀ off ∈ [0, 8, 24], ∀ i < 8, a ≠ (c.physical (frame c + BitVec.ofNat 64 off) + BitVec.ofNat 64 i).toNat) →
    t.mem[a]? = c.initial.mem[a]?

def Abi (outer : Load .linuxRV) (c : Call) (t : RAMMachine) : Prop :=
  t.regs.get? .PC = some (outer.actualCall + 4) ∧
  t.regs.get? .x1 = some c.continuation ∧ t.regs.get? .x2 = some c.stack ∧
  (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 →
    r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
    t.regs.get? r = c.initial.regs.get? r)

def WrittenWithin (c : Call) (es : List TraceEvent) : Prop :=
  ∀ a n, (a,n) ∈ es.filterMap (fun event => event.2.2) →
    n = 8 ∧ (a = c.output ∨ a = frame c ∨ a = frame c + 8 ∨ a = frame c + 24)

def ReadWithin (c : Call) (es : List TraceEvent) : Prop :=
  ∀ a n, (a,n) ∈ es.filterMap (fun event => event.2.1) →
    (n = 8 ∧ (a = frame c ∨ a = table c ∨ a = frame c + 8 ∨ a = frame c + 24)) ∨
    (n = 4 ∧ a = c.stream)

def Interaction : Prop := All fun _ inner c _ es t =>
  WrittenWithin c es ∧ es = CallTrace inner c ∧ Effects c t

def PublicInputs (c : Call) := (c.base, c.state, c.stream, c.output, c.stack)

def SamePublic : Prop :=
  ∀ inner c other, PublicInputs c = PublicInputs other → CallTrace inner c = CallTrace inner other

def Timing : Prop :=
  ∀ (cost : TraceEvent → Nat) inner c other,
    PublicInputs c = PublicInputs other →
      ((CallTrace inner c).map cost).sum = ((CallTrace inner other).map cost).sum

def CalleeCondition : Prop :=
  ∀ outer inner c (e : Entry outer inner c), ∃ call : CalleeInterface outer inner c e,
    (Quic.Handle.RISCV64.retireSteps 11).run c.initial = .ok true call.first.machine ∧
    call.first.machine = call.first.context.p.entry ∧
    call.first.context.p.pc = inner.actualEntry ∧
    call.first.context.p.pc.toNat % 4 = 0 ∧
    StateLayout (Quic.Handle.RISCV64.input call.first.context) call.first.context.p.statePtr
      call.first.context.p.tablePtr call.first.context.p.output ∧
    call.first.context.p.target = inner.actualCall + 4 ∧
    (Quic.Handle.RISCV64.input call.first.context).stride = 352

def Loaded : Prop :=
  ∀ outer inner c, Entry outer inner c →
    outer.actualCall + outer.displacement = outer.actualEntry ∧
    inner.actualCall + inner.displacement = inner.actualEntry ∧
    outer.actualEntry + BitVec.ofNat 64 (Linked.calleeCall .linuxRV) +
      Linked.branchDelta .linuxRV (Linked.nestedBytes .linuxRV) = inner.actualEntry

def Execution : Prop :=
  (∀ outer inner c (e : Entry outer inner c), ∃ (call : CalleeInterface outer inner c e) (t : RAMMachine),
    Invocation inner c call.first (CallTrace inner c) t) ∧
  All (fun _ _ _ _ es _ => es.length = 31)

def Requirements : Quic.Baseline.Requirements where
  image := Linked.image .linuxRV
  referenceStatus := All fun _ _ c e _ t =>
    let i := outerInput c e.mapping
    t.regs.get? .x10 = some (Quic.StreamHandle.run i.table i.slot i.generation).1
  sufficientCapacity := All fun _ _ _ _ _ t => t.regs.get? .x10 ≠ some 1
  referenceOutput := All fun _ _ c e _ t => Output c e.mapping t
  priorContentsIndependent := All fun _ _ c e _ t => ∀ input, outerInput c e.mapping = input →
    ∀ i < 8, t.mem[(c.physical c.output + BitVec.ofNat 64 i).toNat]? =
      some (((Quic.StreamHandle.result input.table input.slot input.generation) >>> (8 * i)).setWidth 8)
  rollback := All fun _ _ c _ _ t => t.regs.get? .x10 ≠ some 0 → t.mem = c.initial.mem
  commitPropagation := All fun _ _ c e _ t => t.regs.get? .x10 = some 0 ∧ Output c e.mapping t ∧ Effects c t
  memoryBounds := All fun _ _ c _ es t => ReadWithin c es ∧ WrittenWithin c es ∧ Effects c t
  resourceOwnership := Interaction
  lifetime := Execution ∧ Interaction
  noBorrowedPendingAccess := Interaction
  cancellationSafety := Interaction
  noDoubleRelease := Interaction
  transferredObligations := Interaction
  calleePreconditions := CalleeCondition
  callingConvention := Loaded ∧ All (fun outer _ c _ _ t => Abi outer c t)
  concurrency := Interaction
  memoryOrdering := Interaction
  terminationAndBounds := Execution
  progressAssumptions := Execution ∧ CalleeCondition
  confidentialityClassification := SamePublic
  publicControlAndAddresses := (All fun _ inner c _ es _ => es = CallTrace inner c) ∧ SamePublic
  callerConfidentialityObligations := SamePublic
  timingModel := Timing
  permittedDisclosure := All fun _ _ c e _ t => t.regs.get? .x10 = some 0 ∧ Output c e.mapping t ∧ Effects c t
  otherTimingClaims := Timing
  interactionReference := Interaction
  effectPaths := Interaction
  queuedOwnership := Interaction
  integrationClaims := Loaded ∧ CalleeCondition

def LinuxExpected : Prop := Equal Requirements

end Quic.StreamHandle.RISCV64
