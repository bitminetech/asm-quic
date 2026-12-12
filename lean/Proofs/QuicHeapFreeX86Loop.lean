import Proofs.QuicHeapFreeX86Push

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Block blockBytes)

def freeHeader (blocks : List Block) (offset : Nat) : Bool :=
  blocks.any fun b => b.offset == offset && b.free

theorem freeHeader_eq {mem : Bytes} {extent : Nat} {heap : Heap mem extent}
    {b : Block} (member : b ∈ heap.blocks) :
    freeHeader heap.blocks b.offset = b.free := by
  have valid := (heap.headers b member).2.2.2.1
  have pos := blockBytes_pos b.order
  obtain ⟨found, _, covers, unique⟩ := heap.complete b.offset (by omega)
  have same : found = b := (unique b member ⟨Nat.le_refl _, by omega⟩).symm
  subst found
  cases hb : b.free
  · apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨c, here, ok⟩ := List.any_eq_true.mp yes
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    have sameC := unique c here ⟨by omega, by have pos := blockBytes_pos c.order; omega⟩
    rw [sameC, hb] at ok
    exact Bool.noConfusion ok.2
  · apply List.any_eq_true.mpr
    exact ⟨b, member, by simp [hb]⟩

def loopTrace (p : Buffers) (start : Nat) (blocks : List Block) (lists : Nat → List Nat) :
    Nat → Nat → Nat → List Event
  | 0, _, _ => stopProbe p
  | fuel+1, offset, order =>
    let buddy := buddyOffset offset order
    if freeHeader blocks buddy then
      stopProbe p ++ basicProbe p start buddy ++ orderProbe p start buddy ++
        if blocks.contains ⟨buddy, order, true⟩ then
          mergeTrace p start offset order (neighbors (lists order) buddy) ++
          loopTrace p start blocks lists fuel (min offset buddy) (order+1)
        else []
    else stopProbe p ++ basicProbe p start buddy

theorem prefix_append {m : Bytes} {extent : Nat} (heap : Heap m extent) (anchor : Block)
    (history : List Merge) (k b : Nat) :
    prefixWrites heap anchor (history ++ [⟨k,b⟩]) =
      prefixWrites heap anchor history ++ unlink heap.start k (heap.freeList k) b := by
  simp [prefixWrites, mergedWrites]

set_option maxHeartbeats 900000 in
theorem coalesce_steps {p : Buffers} {m : Bytes} {heap : Heap m p.extent}
    (fuel : Nat) {s : Cpu} {offset order : Nat} {anchor : Block} {history : List Merge}
    (fuelEq : fuel = heap.top - order)
    (cpu : LoopCPU p heap s 66 offset order) (live : Live p s) (canon : Canonical p)
    (l : Leases p image.length 8)
    (h : History heap anchor offset order history)
    (view : stateBytes (bytes s.mem) p = applyWrites (prefixWrites heap anchor history) m) :
    let r := coalesce heap fuel offset order
    ∃ t, Steps p.entry (loopTrace p heap.start heap.blocks heap.freeList fuel offset order) s t ∧
      LoopCPU p heap t 160 r.offset r.order ∧ Live p t ∧
      bytes t.mem = absoluteWrites p (mergedWrites heap r.merges) (bytes s.mem) ∧
      History heap anchor r.offset r.order (history ++ r.merges) ∧ Frame s t := by
  induction fuel generalizing s offset order history with
  | zero =>
    have atTop : order = heap.top := by have := h.aligned.orderBound; omega
    obtain ⟨t, trace, regs, same, liveT, pres⟩ := loop_gate cpu live canon h.aligned.orderBound
    refine ⟨t, trace, ?_, liveT, ?_, ?_, pres⟩
    · simpa [atTop, coalesce] using regs
    · simp [same, coalesce, mergedWrites, absoluteWrites, applyWrites]
    · simpa [coalesce] using h
  | succ fuel ih =>
    have below : order < heap.top := by omega
    obtain ⟨b, member, atBuddy, _⟩ := buddy_is_header heap h.anchorMember h.aligned below h.orderLower h.coversAnchor
    have flags : freeHeader heap.blocks (buddyOffset offset order) = b.free := by
      rw [← atBuddy]
      exact freeHeader_eq member
    obtain ⟨a, sa, cpuA, memA, liveA, presA⟩ := loop_gate cpu live canon h.aligned.orderBound
    have ca : LoopCPU p heap a 71 offset order := by simpa [Nat.ne_of_lt below] using cpuA
    obtain ⟨v, sv, cv, memV, liveV, presV⟩ := buddy_flag ca liveA canon l h (by simpa [memA] using view) member atBuddy
    have traceV : Steps p.entry (stopProbe p ++ basicProbe p heap.start (buddyOffset offset order)) s v := by
      rw [atBuddy] at sv
      exact steps_append sa sv
    have sameV := memV.trans memA
    have good : ⟨(buddyOffset offset order), order, true⟩ ∈ heap.blocks ↔ b.free = true ∧ b.order = order := by
      have predicate := buddy_predicate heap h.anchorMember h.aligned below h.orderLower h.coversAnchor
      dsimp only at predicate
      rw [predicate, ← atBuddy, (heap.headers b member).2.2.2.2.1, (heap.headers b member).2.2.2.2.2]
      cases b.free <;> simp
    cases hb : b.free
    · have miss : ¬ (⟨(buddyOffset offset order), order, true⟩ : Block) ∈ heap.blocks := by
        intro yes
        simpa [hb] using (good.mp yes).1
      have cv' : LoopCPU p heap v 160 offset order := by simpa [hb] using cv.toLoopCPU
      refine ⟨v, ?_, ?_, liveV, ?_, ?_, presA.trans presV⟩
      · simpa [loopTrace, flags, hb] using traceV
      · simpa [coalesce, List.contains_eq_mem, miss] using cv'
      · simp [coalesce, List.contains_eq_mem, miss, mergedWrites, absoluteWrites, applyWrites, sameV]
      · simpa [coalesce, List.contains_eq_mem, miss] using h
    · have cv' : ProbeCPU p heap v 96 offset order := by simpa [hb] using cv
      obtain ⟨u, su, cu, memU, liveU, presU⟩ :=
        buddy_order cv' liveV canon l h (by simpa [sameV] using view) member atBuddy
      have basic := steps_append traceV (show Steps p.entry (orderProbe p heap.start (buddyOffset offset order)) v u from atBuddy ▸ su)
      have sameU := memU.trans sameV
      have pres := presA.trans (presV.trans presU)
      by_cases sameOrder : b.order = order
      · have found := good.mpr ⟨hb, sameOrder⟩
        have probe : ProbeCPU p heap u 104 offset order := by simpa [sameOrder] using cu
        have pos := blockBytes_pos order
        simp only [blockBytes] at pos
        have offFit : offset < 2^64 := by
          have valid := h.aligned.fits
          have top := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr heap.maximum
          simp only [blockBytes] at valid
          omega
        have buddyFit : (buddyOffset offset order) < 2^64 := by
          have valid := (heap.headers _ found).2.2.2.1
          have top := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr heap.maximum
          change (buddyOffset offset order) + blockBytes order ≤ _ at valid
          simp only [blockBytes] at valid
          omega
        obtain ⟨w, sw, cw, ramW, memW, presW⟩ :=
          merge_round probe liveU canon l h (by simpa [sameU] using view) found offFit buddyFit
        have viewW : stateBytes (bytes w.mem) p =
            applyWrites (prefixWrites heap anchor (history ++ [⟨order,(buddyOffset offset order)⟩])) m := by
          rw [memW, restrict_absolute, sameU, view, prefix_append]
          simp [applyWrites, List.foldl_append]
        have historyW := history_merge h below found
        obtain ⟨t, st, ct, ramT, memT, histT, presT⟩ :=
          ih (by omega) cw ramW historyW viewW
        have trace := steps_append basic (steps_append sw st)
        refine ⟨t, ?_, ?_, ramT, ?_, ?_, pres.trans (presW.trans presT)⟩
        · simpa [loopTrace, flags, hb, List.contains_eq_mem, found, List.append_assoc] using trace
        · simpa [coalesce, List.contains_eq_mem, found] using ct
        · rw [memT, memW, sameU, ← absolute_append]
          simp [coalesce, List.contains_eq_mem, found, mergedWrites]
        · simpa [coalesce, List.contains_eq_mem, found, List.append_assoc] using histT
      · have miss : ¬ (⟨(buddyOffset offset order), order, true⟩ : Block) ∈ heap.blocks := fun yes => sameOrder (good.mp yes).2
        have cu' : LoopCPU p heap u 160 offset order := by simpa [sameOrder] using cu.toLoopCPU
        refine ⟨u, ?_, ?_, liveU, ?_, ?_, pres⟩
        · simpa [loopTrace, flags, hb, List.contains_eq_mem, miss, List.append_assoc] using basic
        · simpa [coalesce, List.contains_eq_mem, miss] using cu'
        · simp [coalesce, List.contains_eq_mem, miss, mergedWrites, absoluteWrites, applyWrites, sameU]
        · simpa [coalesce, List.contains_eq_mem, miss] using h

end Quic.HeapFree.X86_64
