import Proofs.QuicHeapFreeRISCV64Unlink

noncomputable section
namespace Quic.HeapFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.HeapAlloc (Bytes Heap Block Write blockBytes readLE headField link)
open Quic.Put24.Contract (Load)

def mergeTail (p : Buffers) (d offset buddy : Nat) : List Event :=
  [writeEvent p 138 (ptr p (d+4)) 4, plain p 142] ++
  (if offset ≤ buddy then [] else [plain p 146]) ++ [plain p 148, plain p 150]

def mergeTrace (p : Buffers) (start offset order : Nat) (pair : Option Nat × Option Nat) : List Event :=
  let buddy := buddyOffset offset order
  linkTrace p (start+buddy) ++ prevTrace p start order pair.1 ++ nextTrace p start pair.2 ++
    mergeTail p (start+buddy) offset buddy

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem merge_tail {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {offset order : Nat}
    (cpu : ProbeCPU (a := a) load s 138 offset order)
    (member : ⟨buddyOffset offset order, order, true⟩ ∈ a.heap.blocks)
    (offFit : offset < 2^64) (buddyFit : buddyOffset offset order < 2^64) :
    let p := buffers load.actualEntry a
    let buddy := buddyOffset offset order
    ∃ t, Tracked p.entry (mergeTail p (a.heap.start+buddy) offset buddy) s t ∧
      LoopCPU (a := a) load t 68 (min offset buddy) (order+1) ∧
      bytes a t = absoluteWrites p [⟨a.heap.start+buddy+4,4,0⟩] (bytes a s) := by
  dsimp only
  let p := buffers load.actualEntry a
  let buddy := buddyOffset offset order
  let d := a.heap.start+buddy
  let u := storeStep p.entry 138 s (a.physical (ptr p (d+4))) 4 0
  have bounds : buddy % 8 = 0 ∧ d+24 ≤ a.extent := block_bounds a.heap member
  have align := a.heap.startAligned
  have obs : observe (address p.entry 138) 138 s = writeEvent p 138 (ptr p (d+4)) 4 := by
    have rv : reg s .x16 = ptr p d := reg_value cpu.buddyAddr (by decide)
    change writeEvent p 138 (reg s .x16+4) 4 = _
    rw [rv]
    exact congrArg (fun addr => writeEvent p 138 addr 4) (ptr_add p d 4)
  have first := store_state4 entry (off := 138) (bas := 16) (src := 0) cpu.atSite (by decide)
    (by decide) (by decide) cpu.buddyAddr (by rfl) 4 rfl (add_immediate p d 4 4 rfl)
    (by dsimp [d] at bounds ⊢; omega) (by dsimp [d] at bounds ⊢; omega) (by decide) obs
  have wordU : HasWord u 15 (BitVec.ofNat 64 buddy) := word_store_keep cpu.buddyWord
  have offsetU : HasWord u 10 (BitVec.ofNat 64 offset) := word_store_keep cpu.blockOffset
  have gate := one_branch entry (off := 142) (target := 148) (lhs := 15) (rhs := 10) first.2.1
    (by decide) .ge 6 _ _ (by decide) (by decide) wordU offsetU rfl
    (pc_relative _ _ (by decide)) (by decide)
  have cond : Condition.holds .ge (BitVec.ofNat 64 buddy) (BitVec.ofNat 64 offset) = decide (offset ≤ buddy) := by
    change decide ((BitVec.ofNat 64 offset).toNat ≤ (BitVec.ofNat 64 buddy).toNat) = _
    rw [word_ofNat offFit, word_ofNat buddyFit]
  have tail {v : RAMMachine} (atV : At (a := a) load v 148)
      (keep : ∀ n val, xreg n ≠ .x10 → HasWord u n val → HasWord v n val)
      (selected : HasWord v 10 (BitVec.ofNat 64 (min offset buddy))) :
      ∃ t, Tracked p.entry [plain p 148, plain p 150] v t ∧
        LoopCPU (a := a) load t 68 (min offset buddy) (order+1) ∧ t.mem = v.mem := by
    have inc := one_addi entry (off := 148) (src := 5) (dst := 5) atV (by decide)
      (by decide) (by decide) _ (keep _ _ (by decide) (word_store_keep cpu.blockOrder)) 1 rfl
    have sum : BitVec.ofNat 64 order + sign_extend (m := 64) (1 : BitVec 12) = BitVec.ofNat 64 (order+1) :=
      add_word _ _
    rw [sum] at inc
    have jump := one_jal entry (off := 150) (dest := 68) inc.2 (by decide) (-82) rfl
      (pc_relative _ _ (by decide)) (by decide)
    exact ⟨_, tracked_append inc.1 jump.1, ⟨jump.2,
      word_jump_keep (word_set_keep (keep _ _ (by decide) (word_store_keep cpu.heapBase)) (by decide)),
      word_jump_keep (word_set_keep (keep _ _ (by decide) (word_store_keep cpu.headBase)) (by decide)),
      word_jump_keep (word_set_keep selected (by decide)), word_jump_keep (word_set (by decide) _),
      word_jump_keep (word_set_keep (keep _ _ (by decide) (word_store_keep cpu.top)) (by decide))⟩, rfl⟩
  by_cases le : offset ≤ buddy
  · have test : Condition.holds .ge (BitVec.ofNat 64 buddy) (BitVec.ofNat 64 offset) = true :=
      cond.trans (decide_eq_true le)
    simp only [test, if_true] at gate
    obtain ⟨t, rest, final, mem⟩ := tail gate.2 (fun _ _ _ h => word_jump_keep h)
      (by rw [Nat.min_eq_left le]; exact word_jump_keep offsetU)
    refine ⟨t, ?_, final, ?_⟩
    · have event := tracked_append first.1 (tracked_append gate.1 rest)
      simpa only [mergeTail, show offset ≤ buddyOffset offset order from le, if_true, List.nil_append] using event
    · exact (bytes_mem_congr (mem.trans rfl)).trans first.2.2
  · have test : Condition.holds .ge (BitVec.ofNat 64 buddy) (BitVec.ofNat 64 offset) = false :=
      cond.trans (decide_eq_false le)
    simp only [test, Bool.false_eq_true, if_false] at gate
    have move := one_add entry (off := 146) (lhs := 0) (rhs := 15) (dst := 10) gate.2
      (by decide) (by decide) (by decide) (by decide) 0 _ (by rfl) (word_skip_keep wordU) rfl
    have zeroAdd : (0 : Address) + BitVec.ofNat 64 buddy = BitVec.ofNat 64 buddy := BitVec.zero_add _
    rw [zeroAdd] at move
    obtain ⟨t, rest, final, mem⟩ := tail move.2 (fun _ _ hn h => word_set_keep (word_skip_keep h) hn)
      (by rw [Nat.min_eq_right (by omega)]; exact word_set (by decide) _)
    refine ⟨t, ?_, final, ?_⟩
    · have event := tracked_append first.1 (tracked_append gate.1 (tracked_append move.1 rest))
      simpa only [mergeTail, show ¬offset ≤ buddyOffset offset order from le, if_false] using event
    · exact (bytes_mem_congr (mem.trans rfl)).trans first.2.2

theorem merge_round {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {offset order : Nat} {anchor : Block} {history : List Merge}
    (cpu : ProbeCPU (a := a) load s 98 offset order)
    (h : History a.heap anchor offset order history)
    (view : stateBytes (bytes a s) (buffers load.actualEntry a) =
      applyWrites (prefixWrites a.heap anchor history) (stateBytes (bytes a a.initial) (buffers load.actualEntry a)))
    (member : ⟨buddyOffset offset order, order, true⟩ ∈ a.heap.blocks)
    (offFit : offset < 2^64) (buddyFit : buddyOffset offset order < 2^64) :
    let p := buffers load.actualEntry a
    ∃ t, Tracked p.entry (mergeTrace p a.heap.start offset order (linkPair (a := a) offset order)) s t ∧
      LoopCPU (a := a) load t 68 (min offset (buddyOffset offset order)) (order+1) ∧
      bytes a t = absoluteWrites p (unlink a.heap.start order (a.heap.freeList order) (buddyOffset offset order)) (bytes a s) := by
  dsimp only
  obtain ⟨u, first, cpuU, memU⟩ := buddy_links entry cpu h view member
  obtain ⟨v, prev, cpuV, memV⟩ := unlink_previous entry cpuU member
  obtain ⟨w, next, cpuW, memW⟩ := unlink_next entry cpuV
  obtain ⟨t, last, final, memT⟩ := merge_tail entry cpuW member offFit buddyFit
  refine ⟨t, ?_, final, ?_⟩
  · simpa only [mergeTrace, List.append_assoc] using tracked_append first (tracked_append prev (tracked_append next last))
  · rw [memT, memW, memV, bytes_mem_congr memU, ← absolute_append, ← absolute_append]
    rfl

end Quic.HeapFree.RISCV64
