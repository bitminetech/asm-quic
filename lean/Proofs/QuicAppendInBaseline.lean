import Expected.QuicAppendInBaseline
import Proofs.QuicTlsAppendReference
import Proofs.QuicAppendInReference

namespace Quic.AppendIn

open Quic.Baseline Quic.TlsAppend
open Quic.Put24.Contract (Profile Load)

theorem loadPreserved (p : Profile) : Quic.Put24.Contract.LoadPreserved p := by
  intro l
  rw [l.callIdentity, l.entryIdentity, ← l.linkedTarget]
  bv_omega

theorem destination_of_tail (i : Invocation p) :
    i.wrapper.actualEntry + tailDisplacement p = i.leaf.actualEntry := by
  rw [i.wrapper.entryIdentity, i.leaf.entryIdentity, i.sameSlide, i.wrapperEntry, i.leafEntry]
  have linked : linkedWrapper p + tailDisplacement p = linkedLeaf p := by
    cases p <;> decide
  rw [← linked]
  bv_omega

theorem tailNonempty (p : Profile) : 0 < tailLength p := by cases p <;> decide

theorem first_return {p : Profile} {m : Target p}
    {i : Invocation p} {s : m.leaf.State} (h : Entry m i s) :
    i.wrapper.actualEntry ≠ continuation i.leaf := by
  intro same
  apply h.resume
  rw [← same]
  exact ⟨Nat.le_refl _, by change i.wrapper.actualEntry.toNat < i.wrapper.actualEntry.toNat + tailLength p; have := tailNonempty p; omega⟩

structure View {p : Profile} (m : Target p) (i : Invocation p) (s q : m.leaf.State) : Prop where
  key : m.leaf.key i.leaf s = m.leaf.key i.leaf q
  outside : m.leaf.outside s = m.leaf.outside q
  byte : m.leaf.byte s = m.leaf.byte q
  frame : ∀ t, m.leaf.frame q t → m.leaf.frame s t
  abi : ∀ t, m.leaf.abi i.leaf q t → m.leaf.abi i.leaf s t

def CheckedTail {p : Profile} (m : Target p) : Prop :=
  ∀ i s, Entry m i s → ∃ q, m.fetched i s (headEvent i) q ∧ m.leaf.entry i.leaf q ∧
    View m i s q ∧ ∀ e u, m.fetched i s e u → e = headEvent i ∧ u = q

private theorem incoming_result {p : Profile} (m : Target p) (i : Invocation p) (s : m.leaf.State) :
    inResult m i s = TlsAppend.result m.leaf (m.leaf.key i.leaf s) s := by
  unfold inResult TlsAppend.result Quic.AppendIn.reference encoded
  simp only [List.take_append_drop, snapshot, List.length_map, List.length_range]

private theorem equal_head {p : Profile} {m : Target p}
    {i : Invocation p} {s q : m.leaf.State} (h : View m i s q) :
    inResult m i s = inResult m i q := by
  simp only [inResult, h.key, h.byte]

private theorem inputs_of_run {p : Profile} {m : Target p} {i : Invocation p}
    {s t : m.leaf.State} {es : List Access} (head : CheckedTail m)
    (entry : Entry m i s) (run : Run m i s es t) :
    ∃ q rest, m.leaf.entry i.leaf q ∧ m.leaf.run i.leaf q rest t ∧
      es = headEvent i :: rest ∧ View m i s q := by
  obtain ⟨q, _, ready, view, one⟩ := head i s entry
  obtain ⟨e, u, rest, edge, body, rfl⟩ := run
  obtain ⟨rfl, rfl⟩ := one e u edge
  exact ⟨_, rest, ready, body, rfl, view⟩

theorem completed {p : Profile} (m : Target p) (body : Baseline.Equal (TlsAppend.requirements m.leaf))
    (head : CheckedTail m) : Baseline.Equal (requirements m) := by
  have disclosure : Across m fun i s _ t => Disclosure m i s t := by
    intro i s es t initial run
    obtain ⟨q, rest, ready, run, _, view⟩ := inputs_of_run head initial run
    obtain ⟨hs, ho, hf, mem⟩ := body.permittedDisclosure i.leaf q rest t ready run
    refine ⟨?_, ?_, view.frame t hf, ?_⟩
    · unfold Status
      rw [equal_head view, incoming_result]
      exact hs
    · unfold Output
      rw [equal_head view, incoming_result, view.key]
      exact ho
    · rw [view.key, view.byte]
      exact mem
  have capacity : (requirements m).sufficientCapacity := by
    intro i s es t initial run
    change fits (m.leaf.key i.leaf s).used (m.leaf.key i.leaf s).count → _
    intro room
    obtain ⟨q, rest, ready, run, _, view⟩ := inputs_of_run head initial run
    rw [view.key] at room
    exact body.sufficientCapacity i.leaf q rest t ready run room
  have independent : (requirements m).priorContentsIndependent := by
    intro i s es t initial run
    obtain ⟨q, rest, ready, run, _, view⟩ := inputs_of_run head initial run
    change fits _ _ → ∀ j < _, m.leaf.byte t _ = m.leaf.byte s _
    rw [view.key, view.byte]
    exact body.priorContentsIndependent i.leaf q rest t ready run
  have rollback : (requirements m).rollback := by
    intro i s es t initial run failure a
    obtain ⟨q, rest, ready, run, _, view⟩ := inputs_of_run head initial run
    exact (body.rollback i.leaf q rest t ready run failure a).trans (congrFun view.byte a).symm
  have footprint : (requirements m).memoryBounds := by
    intro i s es t initial run
    obtain ⟨q, rest, ready, bodyRun, rfl, view⟩ := inputs_of_run head initial run
    obtain ⟨borrow, _, safe⟩ := body.memoryBounds i.leaf q rest t ready bodyRun
    refine ⟨?_, initial.borrowed, (disclosure i s _ t initial run).2.2, ?_⟩
    · rw [view.key, view.outside]
      exact borrow
    · intro e member
      rcases List.mem_cons.mp member with rfl | member
      · exact .inl ⟨rfl, tailNonempty p, Nat.le_refl _, Nat.le_refl _⟩
      · exact .inr (view.key.symm ▸ safe e member)
  have abi : (requirements m).callingConvention := by
    refine ⟨loadPreserved p, ?_⟩
    intro i s es t initial run
    obtain ⟨q, rest, ready, run, _, view⟩ := inputs_of_run head initial run
    exact view.abi t (body.callingConvention.2 i.leaf q rest t ready run)
  have live : (requirements m).terminationAndBounds := by
    refine ⟨?_, ?_⟩
    · intro i s initial
      obtain ⟨q, step, ready, _, _⟩ := head i s initial
      obtain ⟨rest, t, run⟩ := body.terminationAndBounds.1 i.leaf q ready
      exact ⟨headEvent i :: rest, t, headEvent i, q, rest, step, run, rfl⟩
    · intro i s es t initial run
      obtain ⟨q, rest, ready, tailRun, rfl, view⟩ := inputs_of_run head initial run
      have bound := body.terminationAndBounds.2 i.leaf q rest t ready tailRun
      change rest.length + 1 ≤ 1 + m.leaf.stepsBound (m.leaf.key i.leaf s).count
      rw [view.key]
      omega
  have paired : Paired m Eq := by
    intro i j s u es fs t v first second run run' key
    obtain ⟨q, rest, ready, tailRun, rfl, view⟩ := inputs_of_run head first run
    obtain ⟨r, next, ready', otherRun, rfl, view'⟩ := inputs_of_run head second run'
    have wrapper := congrArg Prod.fst key
    have leaf := congrArg Prod.snd key
    change m.leaf.key i.leaf s = m.leaf.key j.leaf u at leaf
    rw [view.key, view'.key] at leaf
    have agree := body.publicControlAndAddresses i.leaf j.leaf q r rest next t v ready ready' tailRun otherRun leaf
    change i.wrapper.actualEntry = j.wrapper.actualEntry at wrapper
    simp only [headEvent, wrapper, agree]
  have timing : (requirements m).timingModel := by
    intro charge i j s u es fs t v first second run run' key
    rw [paired i j s u es fs t v first second run run' key]
  have calls : Calls m := by
    intro i s es t initial run
    obtain ⟨q, _, atLeaf, _, one⟩ := head i s initial
    refine ⟨?_, ?_⟩
    · intro e u fetched
      exact (one e u fetched).2.symm ▸ atLeaf
    · obtain ⟨u, rest, ready, bodyRun, rfl, _⟩ := inputs_of_run head initial run
      intro e member
      rcases List.mem_cons.mp member with rfl | member
      · exact .inl rfl
      · exact .inr (body.interactionReference i.leaf u rest t ready bodyRun e member)
  exact ⟨fun i s es t a b => (disclosure i s es t a b).1, capacity,
    ⟨ethLibAgrees, fun i s es t a b => (disclosure i s es t a b).2.1⟩, independent, rollback,
    fun i s es t a b => ⟨disclosure i s es t a b, rollback i s es t a b⟩,
    footprint, ⟨footprint, calls⟩, ⟨live, calls⟩, calls, calls, calls, calls, calls, abi,
    ⟨footprint, calls⟩, calls, live, ⟨live, calls⟩, disclosure, paired, paired, timing,
    disclosure, timing, calls, ⟨rollback, calls⟩, calls, calls⟩

end Quic.AppendIn
