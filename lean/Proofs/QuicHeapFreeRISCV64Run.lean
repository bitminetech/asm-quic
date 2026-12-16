import Proofs.QuicHeapFreeRISCV64Push

noncomputable section
namespace Quic.HeapFree.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Registered
open Quic.HeapAlloc (Bytes Heap Block blockBytes readLE)
open Quic.Put24.Contract (Load)

def releaseTrace {m : Bytes} {extent : Nat} (p : Buffers) (heap : Heap m extent) (b : Block) : List Event :=
  let fuel := heap.top - b.order
  let r := coalesce heap fuel b.offset b.order
  entryTrace p heap.start b.offset heap.top ++ loopTrace p heap.start heap.blocks heap.freeList fuel b.offset b.order ++
    pushTrace p heap.start r.offset r.order (heap.freeList r.order).head?

theorem header_bounds {m : Bytes} {extent : Nat} {heap : Heap m extent}
    {anchor : Block} {offset order : Nat} {history : List Merge}
    (h : History heap anchor offset order history) :
    heap.start + offset + 24 ≤ extent ∧ offset < 2^64 := by
  have small := (heap.headers anchor h.anchorMember).1
  have half := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans small h.orderLower)
  have pos : 24 ≤ blockBytes order := by
    change (24 : Nat) ≤ 2 ^ order
    exact Nat.le_trans (by decide : 24 ≤ 2^Quic.HeapAlloc.minimumOrder) half
  have cap := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr heap.maximum
  have fits := h.aligned.fits
  have extentFits := heap.containsHeap.2
  simp only [blockBytes] at pos fits extentFits
  omega

set_option maxHeartbeats 900000 in
theorem release_tracked {load : Load .linuxRV} {a : Invocation}
    (e : LoadedEntry load a) (b : Block)
    (pick : allocatedBlock a.heap (offsetWord (bytes a a.initial) (buffers load.actualEntry a)) = some b) :
    let p := buffers load.actualEntry a
    ∃ t, PresentAfter a.initial t ∧ registered.run load a (releaseTrace p a.heap b) (a,t) ∧
      registered.returned load a (a,t) ∧ reg t .x10 = 0 ∧
      bytes a t = outputBytes (bytes a a.initial) p a.heap := by
  dsimp only
  let p := buffers load.actualEntry a
  let fuel := a.heap.top-b.order
  let r := coalesce a.heap fuel b.offset b.order
  obtain ⟨member, used, _⟩ := allocatedBlock_spec pick
  obtain ⟨s, stepsS, cs, written⟩ := prefix_execution e b pick
  have histS := history_start member used
  have viewS : stateBytes (bytes a s) p =
      applyWrites (prefixWrites a.heap b []) (stateBytes (bytes a a.initial) p) := by
    rw [written, restrict_absolute]
    rfl
  obtain ⟨v, stepsV, cv, memV, histV⟩ := coalesce_steps e fuel rfl cs histS viewS
  have fat : bytes a v = absoluteWrites p (prefixWrites a.heap b r.merges) (bytes a a.initial) := by
    rw [memV, written, ← absolute_append]
    rfl
  have viewV : stateBytes (bytes a v) p =
      applyWrites (prefixWrites a.heap b r.merges) (stateBytes (bytes a a.initial) p) := by
    rw [fat, restrict_absolute]
  have hist : History a.heap b r.offset r.order r.merges := by simpa using histV
  obtain ⟨t, stepsT, pc, ra, frame, out, memT⟩ :=
    push_round e cv hist viewV (header_bounds hist).1 (header_bounds hist).2
  have full := tracked_append (tracked_append stepsS stepsV) stepsT
  refine ⟨t, full.present, ⟨rfl, full.steps, pc⟩, ⟨pc, ra, frame⟩, out, ?_⟩
  rw [memT, fat, ← absolute_append, ← absolute_result (p := p) (mem := bytes a a.initial) a.heap]
  have nonzero := allocatedBlock_pos pick
  have nz : offsetWord (bytes a a.initial) p ≠ 0 := by
    exact Nat.ne_of_gt nonzero.1
  change allocatedBlock a.heap (offsetWord (bytes a a.initial) p) = some b at pick
  simp only [writes, if_neg nz]
  split
  · rename_i absent
    have contradiction := pick.symm.trans absent
    cases contradiction
  · rename_i found eq
    have same : found = b := Option.some.inj (eq.symm.trans pick)
    subst found
    rfl

theorem release_execution {load : Load .linuxRV} {a : Invocation}
    (e : LoadedEntry load a) (b : Block)
    (pick : allocatedBlock a.heap (offsetWord (bytes a a.initial) (buffers load.actualEntry a)) = some b) :
    let p := buffers load.actualEntry a
    ∃ t, registered.run load a (releaseTrace p a.heap b) (a,t) ∧
      registered.returned load a (a,t) ∧ reg t .x10 = 0 ∧
      bytes a t = outputBytes (bytes a a.initial) p a.heap := by
  obtain ⟨t,_,path,done⟩ := release_tracked e b pick
  exact ⟨t,path,done⟩

end Quic.HeapFree.RISCV64
