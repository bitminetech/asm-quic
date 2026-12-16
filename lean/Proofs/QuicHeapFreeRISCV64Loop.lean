import Proofs.QuicHeapFreeRISCV64Merge

noncomputable section
namespace Quic.HeapFree.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)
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

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem coalesce_steps {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    (fuel : Nat) {s : RAMMachine} {offset order : Nat} {anchor : Block} {history : List Merge}
    (fuelEq : fuel = a.heap.top - order)
    (cpu : LoopCPU (a := a) load s 68 offset order)
    (h : History a.heap anchor offset order history)
    (view : stateBytes (bytes a s) (buffers load.actualEntry a) =
      applyWrites (prefixWrites a.heap anchor history)
        (stateBytes (bytes a a.initial) (buffers load.actualEntry a))) :
    let p := buffers load.actualEntry a
      let r := coalesce a.heap fuel offset order
    ∃ t, Tracked p.entry (loopTrace p a.heap.start a.heap.blocks a.heap.freeList fuel offset order) s t ∧
      LoopCPU (a := a) load t 152 r.offset r.order ∧
      bytes a t = absoluteWrites p (mergedWrites a.heap r.merges) (bytes a s) ∧
      History a.heap anchor r.offset r.order (history ++ r.merges) := by
  dsimp only
  let p := buffers load.actualEntry a
  induction fuel generalizing s offset order history with
  | zero =>
    have atTop : order = a.heap.top := by have := h.aligned.orderBound; omega
    obtain ⟨t, trace, regs, same⟩ := loop_gate entry cpu h.aligned.orderBound
    refine ⟨t, trace, ?_, ?_, ?_⟩
    · simpa [atTop, coalesce] using regs
    · simp [bytes_mem_congr same, coalesce, mergedWrites, absoluteWrites, applyWrites]
    · simpa [coalesce] using h
  | succ fuel ih =>
    have below : order < a.heap.top := by omega
    obtain ⟨b, member, atBuddy, _⟩ := buddy_is_header a.heap h.anchorMember h.aligned below h.orderLower h.coversAnchor
    have flags : freeHeader a.heap.blocks (buddyOffset offset order) = b.free := by
      rw [← atBuddy]
      exact freeHeader_eq member
    obtain ⟨g, sa, cpuA, memA⟩ := loop_gate entry cpu h.aligned.orderBound
    have ca : LoopCPU (a := a) load g 72 offset order := by simpa [Nat.ne_of_lt below] using cpuA
    obtain ⟨v, sv, cv, memV⟩ := buddy_flag entry ca h (by simpa only [bytes_mem_congr memA] using view) member atBuddy
    have traceV : Tracked p.entry (stopProbe p ++ basicProbe p a.heap.start (buddyOffset offset order)) s v := by
      rw [atBuddy] at sv
      exact tracked_append sa sv
    have sameV : bytes a v = bytes a s := bytes_mem_congr (memV.trans memA)
    have good : ⟨(buddyOffset offset order), order, true⟩ ∈ a.heap.blocks ↔ b.free = true ∧ b.order = order := by
      have predicate := buddy_predicate a.heap h.anchorMember h.aligned below h.orderLower h.coversAnchor
      dsimp only at predicate
      rw [predicate, ← atBuddy, (a.heap.headers b member).2.2.2.2.1, (a.heap.headers b member).2.2.2.2.2]
      cases b.free <;> simp
    cases hb : b.free
    · have miss : ¬ (⟨(buddyOffset offset order), order, true⟩ : Block) ∈ a.heap.blocks := by
        intro yes
        simpa [hb] using (good.mp yes).1
      have cv' : LoopCPU (a := a) load v 152 offset order := by simpa [hb] using cv.toLoopCPU
      refine ⟨v, ?_, ?_, ?_, ?_⟩
      · simpa [loopTrace, flags, hb] using traceV
      · simpa [coalesce, List.contains_eq_mem, miss] using cv'
      · simp [coalesce, List.contains_eq_mem, miss, mergedWrites, absoluteWrites, applyWrites, sameV]
      · simpa [coalesce, List.contains_eq_mem, miss] using h
    · have cv' : ProbeCPU (a := a) load v 90 offset order := by simpa [hb] using cv
      obtain ⟨u, su, cu, memU⟩ :=
        buddy_order entry cv' h (by simpa [sameV] using view) member atBuddy
      have basic := tracked_append traceV (show Tracked p.entry (orderProbe p a.heap.start (buddyOffset offset order)) v u from atBuddy ▸ su)
      have sameU : bytes a u = bytes a s := (bytes_mem_congr memU).trans sameV
      by_cases sameOrder : b.order = order
      · have found := good.mpr ⟨hb, sameOrder⟩
        have probe : ProbeCPU (a := a) load u 98 offset order := by simpa [sameOrder] using cu
        have pos := blockBytes_pos order
        simp only [blockBytes] at pos
        have offFit : offset < 2^64 := by
          have valid := h.aligned.fits
          have top := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr a.heap.maximum
          simp only [blockBytes] at valid
          omega
        have buddyFit : (buddyOffset offset order) < 2^64 := by
          have valid := (a.heap.headers _ found).2.2.2.1
          have top := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr a.heap.maximum
          change (buddyOffset offset order) + blockBytes order ≤ _ at valid
          simp only [blockBytes] at valid
          omega
        obtain ⟨w, sw, cw, memW⟩ :=
          merge_round entry probe h (by simpa [sameU] using view) found offFit buddyFit
        have viewW : stateBytes (bytes a w) p =
            applyWrites (prefixWrites a.heap anchor (history ++ [⟨order,(buddyOffset offset order)⟩])) (stateBytes (bytes a a.initial) p) := by
          rw [memW, restrict_absolute, sameU, view, prefix_append]
          simp [applyWrites, List.foldl_append, p]
        have historyW := history_merge h below found
        obtain ⟨t, st, ct, memT, histT⟩ :=
          ih (by omega) cw historyW viewW
        have trace := tracked_append basic (tracked_append sw st)
        refine ⟨t, ?_, ?_, ?_, ?_⟩
        · simpa [loopTrace, flags, hb, List.contains_eq_mem, found, List.append_assoc] using trace
        · simpa [coalesce, List.contains_eq_mem, found] using ct
        · rw [memT, memW, sameU, ← absolute_append]
          simp [coalesce, List.contains_eq_mem, found, mergedWrites]
        · simpa [coalesce, List.contains_eq_mem, found, List.append_assoc] using histT
      · have miss : ¬ (⟨(buddyOffset offset order), order, true⟩ : Block) ∈ a.heap.blocks := fun yes => sameOrder (good.mp yes).2
        have cu' : LoopCPU (a := a) load u 152 offset order := by simpa [sameOrder] using cu.toLoopCPU
        refine ⟨u, ?_, ?_, ?_, ?_⟩
        · simpa [loopTrace, flags, hb, List.contains_eq_mem, miss, List.append_assoc] using basic
        · simpa [coalesce, List.contains_eq_mem, miss] using cu'
        · simp [coalesce, List.contains_eq_mem, miss, mergedWrites, absoluteWrites, applyWrites, sameU]
        · simpa [coalesce, List.contains_eq_mem, miss] using h

end Quic.HeapFree.RISCV64
