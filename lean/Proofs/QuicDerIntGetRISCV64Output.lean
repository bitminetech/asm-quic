import Proofs.QuicDerIntGetRISCV64Witness

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

theorem magnitudeBytes {l s m before} (h : Loaded l s) {sign : Bool}
    (accept : path (key l s) = .accepted sign) (done : PublishedBytes h m before 32) :
    slice (liveByte s m) (key l s).magnitude 32 = plannedMagnitude (key l s) := by
  let p := key l s
  change slice (liveByte s m) p.magnitude 32 = plannedMagnitude p
  obtain ⟨_, _, _, _, total, copyEnd, endBound⟩ := path_accept p sign accept
  have inputLen : p.bytes.length = p.count := h.geometry.captured
  have copyFit : p.copyCount ≤ p.bytes.length - p.copyOffset := by omega
  have rightLen : (plannedMagnitude p).length = 32 := by
    simpa [plannedMagnitude, Nat.min_eq_left copyFit] using total
  apply List.ext_getElem ((slice_length _ _ _).trans rightLen.symm)
  intro i il ir
  have hi : i < 32 := by simpa [slice_length] using il
  rw [slice_get _ _ _ _ hi, done.1 i hi]
  change UInt8.ofBitVec (valueAt (s := s) p i) = _
  unfold plannedMagnitude
  by_cases short : i < p.zeroCount
  · rw [List.getElem_append_left (by simpa using short)]
    simp [valueAt, short]
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt short)]
    have raw : p.copyOffset + (i-p.zeroCount) < p.count := by omega
    simp only [List.length_replicate, List.getElem_take, List.getElem_drop, valueAt, if_neg short]
    exact (slice_get (liveByte s s.machine) p.input p.count _ raw).symm

def OutputAt (p : Public) (s t : Guest) : Prop :=
  (match (result p).2 with
    | none => True
    | some v => word t p.next = BitVec.ofNat 64 v.next ∧
      match v.magnitude with
      | none => True
      | some bytes => slice (liveByte t t.machine) p.magnitude 32 = bytes ∧
          CanonicalPrefix ((p.bytes.take p.count).drop p.start) bytes (v.next-p.start)) ∧
    (∀ a, ¬ Published p a → liveByte t t.machine a = liveByte s s.machine a) ∧ Frame s t

theorem verifiedOutput {l s es t} (h : Loaded l s) (run : registered.run l s es t)
    (model : Witness h t) : OutputAt (key l s) s t := by
  let p := key l s
  have plan : result p = plannedResult p := result_plan p h.geometry.captured
  change OutputAt p s t
  unfold OutputAt

  have layout : t = {s with machine := t.machine} := run.1
  have viewEq : liveByte t t.machine = liveByte s t.machine := by
    conv => lhs; arg 1; rw [layout]
    rfl
  have noAccess (outcome : (result p).2 = none) (rd : liveByte s t.machine = liveByte s s.machine) : OutputAt p s t := by
    unfold OutputAt
    simp only [outcome, true_and]
    exact ⟨fun a _ => congrFun (viewEq.trans rd) a, model.frame⟩
  have rejected (outcome : (result p).2 = some ⟨0, none⟩) (cap : 8 ≤ p.nextCapacity)
      (rd : liveByte s t.machine = liveByte s (patchNext l s s.machine 0)) : OutputAt p s t := by
    unfold OutputAt
    rw [outcome]
    have fit := Nat.le_trans cap h.geometry.declaredNext
    refine ⟨⟨?_, trivial⟩, ?_, model.frame⟩
    · unfold word
      have agree : mappedBytes (view t t.machine) p.next 8 =
          mappedBytes (view s (patchNext l s s.machine 0)) p.next 8 :=
        mappedAgreement _ (fun i _ => congrFun (viewEq.trans rd) (address p.next i))
      exact agree.trans (readNextPatch h _ fit _)
    · intro a outside
      rw [viewEq, rd]
      exact readNextOther h _ _ _ fit (fun inside => outside (by
        change (result p).2 = some ⟨0, none⟩ at outcome
        change (region p.next 8).Contains a at inside
        simp [Published, outcome, inside]))
  cases eq : path p with
  | accepted sign =>
    obtain ⟨cap, mag, _, _, _, _, _⟩ := path_accept p sign eq
    have nf := Nat.le_trans cap h.geometry.declaredNext
    have mf := Nat.le_trans mag h.geometry.declaredMagnitude
    let before := patchNext l s s.machine (BitVec.ofNat 64 p.endOffset)
    have cells : PublishedBytes h t.machine before 32 := by
      have out := model.output
      unfold OutputModel at out
      rw [show path (key l s) = _ from eq] at out
      exact out
    have outcome : (result p).2 = some ⟨p.endOffset, some (plannedMagnitude p)⟩ := by
      rw [plan]
      simp [plannedResult, eq]
    rw [outcome]
    refine ⟨⟨?_, ?_, canonicalResult p _ _ outcome rfl⟩, ?_, model.frame⟩
    · have agree : mappedBytes (view t t.machine) p.next 8 = mappedBytes (view s before) p.next 8 := by
        apply mappedAgreement
        intro i hi
        change liveByte t t.machine (address p.next i) = liveByte s before (address p.next i)
        rw [viewEq]
        apply cells.2
        intro inMag
        have inNext : (region p.next s.extents.next).Contains (address p.next i) :=
          contains_of_index _ h.geometry.nextValid (by omega)
        apply h.geometry.outputsDisjoint _ inNext
        refine ⟨inMag.1, ?_⟩
        have bound : (address p.next i).toNat < p.magnitude.toNat + 32 := inMag.2
        change (address p.next i).toNat < p.magnitude.toNat + s.extents.magnitude
        omega
      exact agree.trans (readNextPatch h _ nf _)
    · rw [viewEq]
      exact magnitudeBytes h eq cells
    · intro a outside
      have ng : ¬ (region p.magnitude 32).Contains a := fun hg => outside (by simp [Published, outcome, hg])
      have nn : ¬ (region p.next 8).Contains a := fun hn => outside (by simp [Published, outcome, hn])
      rw [viewEq, cells.2 a ng]
      exact readNextOther h _ _ _ nf nn
  | needNext | needMagnitude =>
    apply noAccess (by rw [plan]; simp [plannedResult, eq])
    simpa [OutputModel, show path (key l s) = _ from eq] using model.output
  | _ =>
    apply rejected (by rw [plan]; simp [plannedResult, eq]) (path_next p (by simp [eq, Path.writesNext]))
    simpa [OutputModel, show path (key l s) = _ from eq] using model.output

theorem allRuns {l s t es} (h : Loaded l s) (one : ∃ u, Witness h u) (run : registered.run l s es t) :
    es = traceRV (key l s) ∧ Witness h t := by
  obtain ⟨u, wu⟩ := one
  obtain ⟨events, state⟩ := Executes.unique run.2.1 wu.run.2.1 run.2.2.1 wu.run.2.2.1
    run.2.2.2 wu.run.2.2.2
  have eq : t = u := run.1.trans ((congrArg (fun m => {s with machine := m}) state).trans wu.run.1.symm)
  exact ⟨events, eq.symm ▸ wu⟩

theorem complete (witness : ∀ l s (h : Loaded l s), ∃ t, Witness h t) :
    LinuxExpected := by
  apply completed registered
  · intro l s es t h run
    have stat := (allRuns h (witness l s h) run).2.status
    change (reg t.machine .x10).toNat = (result (key l s)).1
    rw [result_plan _ h.geometry.captured]
    exact stat
  · intro l s es t h run
    exact verifiedOutput h run (allRuns h (witness l s h) run).2
  · intro l s es t h run e he
    rw [(allRuns h (witness l s h) run).1] at he
    obtain ⟨⟨i, hi, eq⟩, rd, wr⟩ := traceSafe h.geometry e he
    exact ⟨eq ▸ contains_of_index _ h.geometry.codeValid (siteBound hi), rd, wr⟩
  · intro l s es t h run
    have w := (allRuns h (witness l s h) run).2
    exact ⟨run.2.2.1, w.nextPC, w.frame⟩
  · constructor
    · intro l s h
      obtain ⟨t, w⟩ := witness l s h
      exact ⟨_, t, w.run⟩
    · intro l s es t h run
      rw [(allRuns h (witness l s h) run).1]
      exact traceBound _
  · intro l s es t l' s' es' t' h h' eq run run'
    rw [(allRuns h (witness l s h) run).1, (allRuns h' (witness l' s' h') run').1]
    exact congrArg traceRV eq
  · intro l s es t h run
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rw [(allRuns h (witness l s h) run).1] at he
    obtain ⟨⟨i, hi, eq⟩, _, _⟩ := traceSafe h.geometry e he
    have member : e.pc ∈ sites.map (address (key l s).entry) :=
      List.mem_map.mpr ⟨i, hi, eq.symm⟩
    change (if e.pc ∈ sites.map (address (key l s).entry) then none else some _) = none
    simp [member]

end Quic.DerIntGet.RISCV64
