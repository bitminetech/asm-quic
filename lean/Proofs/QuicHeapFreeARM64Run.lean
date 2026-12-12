import Proofs.QuicHeapFreeARM64Loop

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Registered
open Quic.HeapAlloc (Bytes Heap Block blockBytes readLE)
open Quic.Put24.Contract (Load)

def releaseTrace {m : Bytes} {extent : Nat} (p : Buffers) (heap : Heap m extent) (b : Block) : List Event :=
  let fuel := heap.top - b.order
  let r := coalesce heap fuel b.offset b.order
  entryTrace p heap.start b.offset ++ loopTrace p heap.start heap.blocks heap.freeList fuel b.offset b.order ++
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
theorem release_execution {os : OS} {load : Load os.profile} {a : Invocation}
    (e : LoadedEntry load a) (b : Block)
    (pick : allocatedBlock a.heap (offsetWord (bytes a.initial.mem) (buffers load.actualEntry a)) = some b) :
    let p := buffers load.actualEntry a
    ∃ t, (registered os).run load a (releaseTrace p a.heap b) t ∧
      (registered os).returned load a t ∧ reg t 0 = 0 ∧
      bytes t.mem = outputBytes (bytes a.initial.mem) p a.heap := by
  dsimp only
  let p := buffers load.actualEntry a
  let fuel := a.heap.top-b.order
  let r := coalesce a.heap fuel b.offset b.order
  obtain ⟨member, used, _⟩ := allocatedBlock_spec pick
  obtain ⟨s, stepsS, cs, ps, memS, ramS⟩ := prefix_steps e b pick
  have histS := history_start member used
  have boundUsed : (usedWrite (stateBytes (bytes a.initial.mem) p) b).value < 2^64 := by
    have count := (a.initial.mem.read64 (ptr p 960)).isLt
    have fit : 960+8 ≤ p.extent := by
      change 960+8 ≤ a.extent
      have lo := a.heap.containsHeap.1
      have hi := a.heap.containsHeap.2
      unfold Quic.HeapAlloc.fixedBytes at lo
      omega
    rw [read_state64 (ram_entry e) fit] at count
    change readLE (stateBytes (bytes a.initial.mem) p) 960 8 < 2^64 at count
    unfold usedWrite Quic.HeapAlloc.heapUsedField
    dsimp
    omega
  have fitUsed : 960+8 ≤ p.extent := by
    change 960+8 ≤ a.extent
    have lo := a.heap.containsHeap.1
    have hi := a.heap.containsHeap.2
    unfold Quic.HeapAlloc.fixedBytes at lo
    omega
  have written : bytes s.mem = absoluteWrites p (prefixWrites a.heap b []) (bytes a.initial.mem) := by
    rw [memS]
    exact store64_bytes (ram_entry e) fitUsed boundUsed
  have liveS := ps.status.trans e.live
  have viewS : stateBytes (bytes s.mem) p =
      applyWrites (prefixWrites a.heap b []) (stateBytes (bytes a.initial.mem) p) := by
    rw [written, restrict_absolute]
  obtain ⟨v, stepsV, cv, ramV, memV, histV, pv⟩ := coalesce_steps fuel rfl cs ramS liveS histS viewS
  have fat : bytes v.mem = absoluteWrites p (prefixWrites a.heap b r.merges) (bytes a.initial.mem) := by
    rw [memV, written, ← absolute_append]
    rfl
  have viewV : stateBytes (bytes v.mem) p =
      applyWrites (prefixWrites a.heap b r.merges) (stateBytes (bytes a.initial.mem) p) := by
    rw [fat, restrict_absolute]
  have hist : History a.heap b r.offset r.order r.merges := by simpa using histV
  obtain ⟨t, stepsT, ret, out, _, memT, pt⟩ :=
    push_round cv ramV (pv.status.trans liveS) hist viewV (header_bounds hist).1 (header_bounds hist).2
  have sameReg : reg v 30 = reg a.initial 30 := (ps.trans pv).regs (30#5) (by decide)
  obtain ⟨_, _, _, _, linked, _, _, _⟩ := e.linked
  have done : t.pc = returnPC load := ret.trans (sameReg.trans linked)
  refine ⟨t, ⟨steps_append (steps_append stepsS stepsV) stepsT, done⟩,
    Preserved.returned os load e (ps.trans (pv.trans pt)) done, out, ?_⟩
  rw [memT, fat, ← absolute_append, ← absolute_result (p := p) (mem := bytes a.initial.mem) a.heap]
  have nonzero := allocatedBlock_pos pick
  have nz : offsetWord (bytes a.initial.mem) p ≠ 0 := by
    exact Nat.ne_of_gt nonzero.1
  change allocatedBlock a.heap (offsetWord (bytes a.initial.mem) p) = some b at pick
  simp only [writes, if_neg nz]
  split
  · rename_i absent
    have contradiction := pick.symm.trans absent
    cases contradiction
  · rename_i found eq
    have same : found = b := Option.some.inj (eq.symm.trans pick)
    subst found
    rfl

end Quic.HeapFree.ARM64
