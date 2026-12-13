import Proofs.QuicDerSigGetARM64FirstReturn

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (address slice)

structure RegisteredInteger (os : OS) : Prop where
  entry : integerEntry os.profile = Quic.DerIntGet.linkedEntry os.profile
  first : address (linkedEntry os.profile) 116 ∈ Quic.DerIntGet.linkedCalls os.profile
  second : address (linkedEntry os.profile) 152 ∈ Quic.DerIntGet.linkedCalls os.profile

variable {os : OS}

theorem resultStatus (reg : RegisteredInteger os) :
    Results (registered os) fun l g _ t =>
      ((registered os).status t).toNat = (result (key (os := os) l g.state)).1 := by
  intro l g es t h run
  let p := key (os := os) l g.state
  obtain ⟨_, published⟩ := allPublications h reg.entry reg.first reg.second run
  change Publication p g.state.mem t.state at published
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · simp only [Publication, if_pos short] at published
    have result := published.1
    change (t.state.readReg64 .x0).toNat = (Quic.DerSigGet.result p).1
    rw [result]
    simp [Quic.DerSigGet.result, reference, short]
  · simp only [Publication, if_neg short] at published
    have outcome := published
    change (t.state.readReg64 .x0).toNat = (result p).1
    rw [outcome.1.status]
    simp [result, reference, short]

theorem statusCapacity (reg : RegisteredInteger os) :
    Results (registered os) fun l g _ t =>
      (registered os).status t = 1 ↔
        (key (os := os) l g.state).foundCapacity < 8 ∨ (key (os := os) l g.state).signatureCapacity < 64 := by
  intro l g es t h run
  let p := key (os := os) l g.state
  obtain ⟨_, published⟩ := allPublications h reg.entry reg.first reg.second run
  change Publication p g.state.mem t.state at published
  change t.state.readReg64 .x0 = 1 ↔ p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · simp only [Publication, if_pos short] at published
    have status := published.1
    simp [status, short]
  · simp only [Publication, if_neg short] at published
    have outcome := published
    simp [outcome.1.status, short]

theorem statusCommit (reg : RegisteredInteger os) :
    Results (registered os) fun l g _ t =>
      (registered os).status t = 0 ↔ ((result (key (os := os) l g.state)).2).isSome := by
  intro l g es t h run
  let p := key (os := os) l g.state
  obtain ⟨_, published⟩ := allPublications h reg.entry reg.first reg.second run
  change Publication p g.state.mem t.state at published
  change t.state.readReg64 .x0 = 0 ↔ ((result p).2).isSome
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · simp only [Publication, if_pos short] at published
    have status := published.1
    simp [result, reference, status, short]
  · simp only [Publication, if_neg short] at published
    have outcome := published
    simp [result, reference, outcome.1.status, short]

theorem rollbackOnShort (reg : RegisteredInteger os) :
    Results (registered os) fun l g _ t =>
      (registered os).status t ≠ 0 → ∀ a, ¬(key (os := os) l g.state).stackWritable.Contains a →
        t.state.mem.read8 a = g.state.mem.read8 a := by
  intro l g es t h run nonzero a outside
  let p := key (os := os) l g.state
  obtain ⟨_, published⟩ := allPublications h reg.entry reg.first reg.second run
  change Publication p g.state.mem t.state at published
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · simp only [Publication, if_pos short] at published
    exact published.2.2.2.2.read8 outside
  · simp only [Publication, if_neg short] at published
    exact (nonzero published.1.status).elim

theorem checkedOutputs (reg : RegisteredInteger os) : Output (registered os) := by
  intro l g es t h run
  let p := key (os := os) l g.state
  obtain ⟨_, published⟩ := allPublications h reg.entry reg.first reg.second run
  change Publication p g.state.mem t.state at published
  by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
  · have no := (show (result p).2 = none from by simp [result, reference, short])
    simp only [Publication, if_pos short] at published
    refine ⟨?_, fun _ _ outside => published.2.2.2.2.read8 outside,
      run.2.2.2, published.2.2.2.2.1⟩
    intro v outcome
    change (result p).2 = some v at outcome
    rw [no] at outcome
    contradiction
  · simp only [Publication, if_neg short] at published
    have value : (result p).2 = some (read p.bytes) := by
      unfold result reference
      rw [if_neg short, List.take_of_length_le (Nat.le_of_eq h.geometry.captured)]
    refine ⟨?_, ?_, run.2.2.2, published.2.1⟩
    · intro v outcome
      change (result p).2 = some v at outcome
      have equal := Option.some.inj (value.symm.trans outcome)
      subst v
      exact ⟨published.1.found, published.1.r, published.1.s⟩
    · intro a absent offStack
      apply published.2.read8
      intro changed
      change ¬Published p a at absent
      rw [Published, value] at absent
      exact changed.elim offStack absent

theorem exactPublicTrace (reg : RegisteredInteger os) : PublicTrace (registered os) := by
  intro l g es t l' g' es' t' h h' same run run'
  obtain ⟨left, _⟩ := allPublications h reg.entry reg.first reg.second run
  obtain ⟨right, _⟩ := allPublications h' reg.entry reg.first reg.second run'
  change key (os := os) l g.state = key (os := os) l' g'.state at same
  exact left.trans ((congrArg publicTrace same).trans right.symm)

theorem exactTiming (reg : RegisteredInteger os) : PublicTiming (registered os) := by
  intro charge l g es t l' g' es' t' h h' same run run'
  rw [exactPublicTrace reg l g es t l' g' es' t' h h' same run run']

private theorem wordSlice {m t : Memory} {a : Address} (same : m.read64 a = t.read64 a) :
    slice m.read8 a 8 = slice t.read8 a 8 := by
  unfold slice
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  have bound : i < 8 := List.mem_range.mp hi
  have options : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  change m.read8 (a + BitVec.ofNat 64 i) = t.read8 (a + BitVec.ofNat 64 i)
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold Memory.read64 at same
    dsimp only at same
    generalize m.read8 (a + 0#64) = m0 at same ⊢
    generalize m.read8 (a + 1#64) = m1 at same ⊢
    generalize m.read8 (a + 2#64) = m2 at same ⊢
    generalize m.read8 (a + 3#64) = m3 at same ⊢
    generalize m.read8 (a + 4#64) = m4 at same ⊢
    generalize m.read8 (a + 5#64) = m5 at same ⊢
    generalize m.read8 (a + 6#64) = m6 at same ⊢
    generalize m.read8 (a + 7#64) = m7 at same ⊢
    generalize t.read8 (a + 0#64) = t0 at same ⊢
    generalize t.read8 (a + 1#64) = t1 at same ⊢
    generalize t.read8 (a + 2#64) = t2 at same ⊢
    generalize t.read8 (a + 3#64) = t3 at same ⊢
    generalize t.read8 (a + 4#64) = t4 at same ⊢
    generalize t.read8 (a + 5#64) = t5 at same ⊢
    generalize t.read8 (a + 6#64) = t6 at same ⊢
    generalize t.read8 (a + 7#64) = t7 at same ⊢
    bv_decide

theorem outputsIndependent (reg : RegisteredInteger os) : Independent (registered os) := by
  intro l g es t l' g' es' t' h h' same run run'
  have first := (checkedOutputs reg l g es t h run).1
  have second := (checkedOutputs reg l' g' es' t' h' run').1
  rw [← same] at second ⊢
  let p := key (os := os) l g.state
  change Publications (registered os) t p = Publications (registered os) t' p
  cases value : (result p).2 with
  | none => simp [Publications, value]
  | some v =>
    have out := first v value
    have out' := second v value
    have foundSame : t.state.mem.read64 p.found = t'.state.mem.read64 p.found :=
      out.1.trans out'.1.symm
    have words := wordSlice foundSame
    have r : v.r.toList.map (fun _ => (p.signature, slice t.state.mem.read8 p.signature 32)) =
        v.r.toList.map (fun _ => (p.signature, slice t'.state.mem.read8 p.signature 32)) := by
      cases r : v.r with
      | none => simp
      | some bytes =>
        have a : slice t.state.mem.read8 p.signature 32 = bytes := out.2.1 bytes r
        have b : slice t'.state.mem.read8 p.signature 32 = bytes := out'.2.1 bytes r
        rw [a, b]
    have s : v.s.toList.map (fun _ => (address p.signature 32, slice t.state.mem.read8 (address p.signature 32) 32)) =
        v.s.toList.map (fun _ => (address p.signature 32, slice t'.state.mem.read8 (address p.signature 32) 32)) := by
      cases s : v.s with
      | none => simp
      | some bytes =>
        have a : slice t.state.mem.read8 (address p.signature 32) 32 = bytes := out.2.2 bytes s
        have b : slice t'.state.mem.read8 (address p.signature 32) 32 = bytes := out'.2.2 bytes s
        rw [a, b]
    simp only [Publications, value, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, registered]
    change [(p.found, slice t.state.mem.read8 p.found 8)] ++ _ ++ _ =
      [(p.found, slice t'.state.mem.read8 p.found 8)] ++ _ ++ _
    rw [words, r, s]

private theorem headerLength (p : Public) : (headerTrace p).length ≤ 22 := by
  have c : (capacityTrace p).length ≤ 6 := by
    unfold capacityTrace
    split <;> simp
  have n : (countTrace p).length ≤ 5 := by
    unfold countTrace
    split <;> simp
  have parsed : (tagTrace p ++
      if (p.bytes[0]?.getD 0).toBitVec.toNat = 48 then lengthTrace p else []).length ≤ 7 := by
    split <;> simp [tagTrace, lengthTrace]
  unfold headerTrace
  simp only [List.length_append]
  split <;> simp only [stackTrace, argTrace, List.length_nil, List.length_cons] <;> omega

theorem traceLength (p : Public) : (publicTrace p).length ≤ 576 := by
  have head := headerLength p
  have first := Quic.DerIntGet.ARM64.traceBound (integerPublic p (address p.entry 120) 2 0)
  have second := Quic.DerIntGet.ARM64.traceBound (integerPublic p (address p.entry 156) (integerNext p 2) 32)
  unfold publicTrace
  split
  · unfold sizingTrace capacityTrace stackTrace
    split <;> simp
  · split
    · simp [rejectHeaderTrace, publicationTrace, returnTrace]
      omega
    · unfold acceptedTrace
      simp only [List.length_append]
      split
      · simp [firstSetupTrace, nextTrace, publicationTrace, returnTrace]
        omega
      · have check : (finalCheckTrace p (decide (integerNext p (integerNext p 2) = p.count))).length ≤ 6 := by
          unfold finalCheckTrace
          split <;> simp
        simp [firstSetupTrace, nextTrace, publicationTrace, returnTrace, secondSetupTrace]
        omega

theorem boundedReturns (reg : RegisteredInteger os) : Bounded (registered os) := by
  constructor
  · intro l g entry
    obtain ⟨t, run, _, _⟩ := publicationWitness entry reg.entry reg.first reg.second
    exact ⟨_, t, run⟩
  · intro l g es t entry run
    obtain ⟨trace, _⟩ := allPublications entry reg.entry reg.first reg.second run
    rw [trace]
    exact traceLength _

open Quic.DerIntGet (Access region)
open Quic.Put24.Contract (Load)

private theorem wrapperOrdinary {p : Public} {es : List Access} (sites : WrapperSites p es) :
    ∀ e ∈ es, e.pc ∈ offsetsARM64.map (address p.entry) := by
  intro e he
  obtain ⟨i, bound, aligned, pc⟩ := sites e he
  have words : offsetsARM64 = (List.range 53).map (fun n => 4*n) := by decide +kernel
  rw [pc, words, List.map_map]
  refine List.mem_map.mpr ⟨i/4, List.mem_range.mpr (by omega), ?_⟩
  have eq : 4 * (i/4) = i := by omega
  simp only [Function.comp_apply, eq]

private theorem integerOrdinary {l : Load os.profile} {g : Invocation} (h : Loaded os l g)
    {start slot resume : Nat} (enough : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (atSlot : slot = 0 ∨ slot = 32) (atReturn : resume = 120 ∨ resume = 156) :
    let p := key (os := os) l g.state
    ∀ e ∈ Quic.DerIntGet.ARM64.traceArm (integerPublic p (address p.entry resume) start slot),
      e.pc ∈ Quic.DerIntGet.ARM64.ordinary p.integerEntry := by
  let p := key (os := os) l g.state
  have geom : Geometry os.profile 212 256 p g.extents := h.geometry
  have inner := integerGeometry (start := start) geom h.stackAligned enough atSlot atReturn rfl
  dsimp only
  intro e he
  obtain ⟨i, bound, atSite⟩ := (Quic.DerIntGet.ARM64.traceSafe inner e he).1
  rw [atSite]
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr bound, rfl⟩

theorem noInteraction (reg : RegisteredInteger os) : Interaction (registered os) := by
  intro l g es t h run
  let p := key (os := os) l g.state
  obtain ⟨trace, _⟩ := allPublications h reg.entry reg.first reg.second run
  have wrapper {events} (known : WrapperSites p events) :
      ∀ e ∈ events, e.pc ∈ (registered os).ordinary p :=
    fun e he => List.mem_append_left _ (wrapperOrdinary known e he)
  have ordinary : ∀ e ∈ publicTrace p, e.pc ∈ (registered os).ordinary p := by
    unfold publicTrace
    by_cases short : p.foundCapacity < 8 ∨ p.signatureCapacity < 64
    · rw [if_pos short]
      exact wrapper (sizingSites p)
    · rw [if_neg short]
      split
      · exact wrapper (rejectionSites p)
      · have enough : 64 ≤ p.signatureCapacity := Nat.le_of_not_gt (fun e => short (Or.inr e))
        exact acceptedTraceAll (fun _ => wrapper)
          (fun e he => List.mem_append_right _ (integerOrdinary h enough (Or.inl rfl) (Or.inl rfl) e he))
          (fun e he => List.mem_append_right _ (integerOrdinary h enough (Or.inr rfl) (Or.inr rfl) e he))
  rw [trace]
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  exact if_pos (ordinary e he)

theorem mappedCallees (reg : RegisteredInteger os) : Results (registered os) (registered os).mappedCalls := by
  intro l g es t h run
  obtain ⟨u, witness, _, mapped, _⟩ := publicationWitness h reg.entry reg.first reg.second
  have ⟨trace, machine⟩ := unique run.1 witness.1 run.2.1 witness.2.1 run.2.2.1 witness.2.2.1
  have invocation : t = u := by
    cases t
    cases u
    simp_all only [registered]
  rwa [trace, invocation]

theorem checkedABI (reg : RegisteredInteger os) :
    Results (registered os) fun l s _ t => (registered os).abi l s t := by
  intro l g es t h run
  obtain ⟨u, witness, _, _, frame⟩ := publicationWitness h reg.entry reg.first reg.second
  have ⟨_, machine⟩ := unique run.1 witness.1 run.2.1 witness.2.1 run.2.2.1 witness.2.2.1
  have live : u.state.status = .Running := by
    have same := congrArg State.status frame.2
    exact same.trans h.live
  exact ⟨run.2.1, machine.symm ▸ live, machine.symm ▸ frame⟩

end Quic.DerSigGet.ARM64
