import Proofs.QuicLayoutRVExecute

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

attribute [local irreducible] readWord byteAt word patchWord storeAt evaluate

private theorem replayResult {l : Load .linuxRV} {s t : State} {trace : List Observation}
    (h : Entry l s) (run : registered.fetched l s trace t) :
    trace = canonicalTrace s.context ∧ Correct s t.machine (outcome s.context) := by
  obtain ⟨u, path, result⟩ := replay h
  obtain ⟨events, final⟩ := fetched_deterministic run.2 path
  exact ⟨events, final.symm ▸ result⟩

private theorem bounds {c : Context} {r : Result} (success : outcome c = .layout r) :
    r.stateSize < 2^64 ∧ r.connectionOffset < 2^64 ∧ r.streamOffset < 2^64 ∧ r.heapOffset < 2^64 := by
  unfold outcome evaluate at success
  split at success
  · contradiction
  split at success
  · contradiction
  dsimp only at success
  split at success
  next ok =>
    injection success with eq
    subst r
    obtain ⟨a,b,_,d,e⟩ := layoutBounds _ ok
    omega
  contradiction

private theorem unchanged {s t : State} (ctx : t.context = s.context) (mem : t.machine.mem = s.machine.mem) :
    (∀ a, registered.read t a = registered.read s a) ∧ registered.memoryFrame s t := by
  constructor
  · intro a
    change (t.machine.mem[physicalIndex t.context a]?).map UInt8.ofBitVec = _
    rw [ctx, mem]
    rfl
  · intro i _
    rw [mem]

private theorem replayOutput : registered.All fun l s _ t =>
    registered.output l s t (registered.reference l s) := by
  intro l s trace t h run
  have mem := (replayResult h run).2.mem
  change registered.output l s t (outcome s.context)
  cases eq : outcome s.context with
  | layout r =>
    rw [eq] at mem
    exact output_success r (bounds eq) mem run.1
  | small | invalid =>
    rw [eq] at mem
    obtain ⟨reads,frame⟩ := unchanged run.1 mem
    exact ⟨fun a _ => reads a, frame, trivial⟩

private theorem replayRollback : registered.All fun _ s _ t => registered.statusWord t ≠ some 0 →
    (∀ a, registered.read t a = registered.read s a) ∧ registered.memoryFrame s t := by
  intro l s trace t h run failed
  have result := (replayResult h run).2
  have mem := result.mem
  have code := result.result
  cases eq : outcome s.context with
  | layout r =>
    rw [eq] at code
    exact (failed code).elim
  | small | invalid =>
    rw [eq] at mem
    exact unchanged run.1 mem

private theorem replayStatus : registered.All fun l s _ t =>
    registered.statusWord t = some (BitVec.ofNat 64 (status (registered.reference l s))) := by
  intro l s trace t h run
  exact (replayResult h run).2.result

private theorem replayCapacity : registered.All fun l s _ t =>
    registered.statusWord t = some 1 ↔ (registered.publicKey l s).outputExtent < resultSize := by
  intro l s trace t h run
  rw [replayStatus l s trace t h run]
  change some (BitVec.ofNat 64 (status (outcome s.context))) = some 1 ↔
    (key s.context).outputExtent < resultSize
  unfold outcome evaluate
  split
  next short => simp only [short, status]; decide
  next room =>
    rw [iff_false_intro room]
    split
    · decide
    dsimp only
    split <;> simp only [status] <;> decide

private theorem replayABI : registered.All fun l s _ t => registered.returned l s t := by
  intro l s trace t h run
  have result := (replayResult h run).2
  have frame := result.frame
  change ControlsAgree s.context.entry t.machine at frame
  refine ⟨result.pc.trans (congrArg some h.link), ?_⟩
  change ControlsAgree s.machine t.machine
  rw [h.initial]
  exact frame

private theorem replayPublic : registered.publicTrace := by
  intro l s t trace d u events h h' same run run'
  rw [(replayResult h run).1, (replayResult h' run').1]
  exact trace_public same

private theorem replayLoading : LoadPreserved .linuxRV := by
  intro l
  rw [l.callIdentity, l.entryIdentity, BitVec.add_assoc, BitVec.add_comm l.slide,
    ← BitVec.add_assoc, l.linkedTarget]

theorem linux_equal : LinuxExpected := by
  have output := replayOutput
  have existsRun : ∀ l s, registered.admitted l s → ∃ a t, registered.fetched l s a t := by
    intro l s h
    obtain ⟨t, path, _⟩ := replay h
    exact ⟨_, ⟨s.context,t⟩, rfl, path⟩
  have bounded : registered.All fun _ _ a _ => a.length ≤ registered.steps := by
    intro l s a t h run
    rw [(replayResult h run).1]
    exact (trace_safe h).1
  have execution := And.intro existsRun bounded
  have abi := replayABI
  have allowed : registered.All fun l s a _ => registered.allowedReads l s a := by
    intro l s a t h run
    rw [(replayResult h run).1]
    intro o member
    exact ((trace_safe h).2 o member).2 o (List.mem_singleton_self _)
  have footprints : registered.All fun l s a _ =>
      Registered.Footprint .linuxRV registered.image (registered.publicKey l s) a := by
    intro l s a t h run
    rw [(replayResult h run).1]
    intro o member
    exact ((trace_safe h).2 o member).1 o (List.mem_singleton_self _)
  have traceEq := replayPublic
  have rollback := replayRollback
  have interaction : registered.All fun l s a t => registered.allowedReads l s a ∧ registered.returned l s t :=
    fun l s a t h run => ⟨allowed l s a t h run, abi l s a t h run⟩
  have disclosure : registered.All fun l s a t =>
      registered.allowedReads l s a ∧ registered.output l s t (registered.reference l s) ∧
      registered.statusWord t = some (BitVec.ofNat 64 (status (registered.reference l s))) :=
    fun l s a t h run => ⟨allowed l s a t h run, output l s a t h run, replayStatus l s a t h run⟩
  have timing : ∀ timing env l s t a d u b,
      registered.admitted l s → registered.admitted l d →
      registered.publicKey l s = registered.publicKey l d →
      registered.fetched l s a t → registered.fetched l d b u → timed timing env a = timed timing env b := by
    intro timing env l s t a d u b h h' same run run'
    rw [traceEq l s t a d u b h h' same run run']
  exact
    { referenceStatus := replayStatus
      sufficientCapacity := replayCapacity
      referenceOutput := output
      priorContentsIndependent := ⟨traceEq,allowed⟩
      rollback := rollback
      commitPropagation := output
      memoryBounds := footprints
      resourceOwnership := ⟨footprints,interaction⟩
      lifetime := ⟨execution,interaction⟩
      noBorrowedPendingAccess := interaction
      cancellationSafety := interaction
      noDoubleRelease := interaction
      transferredObligations := interaction
      calleePreconditions := interaction
      callingConvention := ⟨replayLoading,abi⟩
      concurrency := ⟨footprints,interaction⟩
      memoryOrdering := interaction
      terminationAndBounds := execution
      progressAssumptions := ⟨execution,interaction⟩
      confidentialityClassification := disclosure
      publicControlAndAddresses := traceEq
      callerConfidentialityObligations := traceEq
      timingModel := timing
      permittedDisclosure := disclosure
      otherTimingClaims := timing
      interactionReference := interaction
      effectPaths := ⟨rollback,interaction⟩
      queuedOwnership := interaction
      integrationClaims := interaction }

end Quic.Layout.RISCV64
