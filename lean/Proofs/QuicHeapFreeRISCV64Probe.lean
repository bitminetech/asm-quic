import Proofs.QuicHeapFreeRISCV64Entry

noncomputable section
namespace Quic.HeapFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.HeapAlloc (Bytes Heap Block blockBytes readLE)
open Quic.Put24.Contract (Load)

def stopProbe (p : Buffers) : List Event := [plain p 68]

def basicProbe (p : Buffers) (start buddy : Nat) : List Event :=
  [plain p 72, plain p 74, plain p 78, plain p 80,
    readEvent p 84 (ptr p (start+buddy+4)) 4, plain p 88]

def orderProbe (p : Buffers) (start buddy : Nat) : List Event :=
  [readEvent p 90 (ptr p (start+buddy)) 4, plain p 94]

structure ProbeCPU {a : Invocation} (load : Load .linuxRV) (s : RAMMachine)
    (off offset order : Nat) : Prop extends LoopCPU (a := a) load s off offset order where
  buddyWord : HasWord s 15 (BitVec.ofNat 64 (buddyOffset offset order))
  buddyAddr : HasWord s 16 (ptr (buffers load.actualEntry a) (a.heap.start+buddyOffset offset order))

theorem word_eq {n m : Nat} (hn : n < 2^64) (hm : m < 2^64) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 m ↔ n = m := by
  constructor
  · intro eq
    have seen := congrArg BitVec.toNat eq
    rwa [word_ofNat hn, word_ofNat hm] at seen
  · rintro rfl
    rfl

theorem loop_gate {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {offset order : Nat} (cpu : LoopCPU (a := a) load s 68 offset order)
    (ord : order ≤ a.heap.top) :
    let p := buffers load.actualEntry a
    let site := if order = a.heap.top then 152 else 72
    ∃ t, Tracked p.entry (stopProbe p) s t ∧ LoopCPU (a := a) load t site offset order ∧ t.mem = s.mem := by
  dsimp only
  let p := buffers load.actualEntry a
  have run := one_branch entry (off := 68) (target := 152) (lhs := 5) (rhs := 6) cpu.atSite
    (by decide) .ge 84 (BitVec.ofNat 64 order) (BitVec.ofNat 64 a.heap.top)
    (by decide) (by decide) cpu.blockOrder cpu.top rfl
    (pc_relative p.entry (off := 68) (dest := 152) _ (by decide)) (by decide)
  have cond : Condition.holds .ge (BitVec.ofNat 64 order) (BitVec.ofNat 64 a.heap.top) =
      decide (a.heap.top ≤ order) := by
    change decide ((BitVec.ofNat 64 a.heap.top).toNat ≤ (BitVec.ofNat 64 order).toNat) = _
    have max := a.heap.maximum
    rw [word_ofNat (by omega : a.heap.top < 2^64), word_ofNat (by omega : order < 2^64)]
  by_cases eq : order = a.heap.top
  · have b : Condition.holds .ge (BitVec.ofNat 64 order) (BitVec.ofNat 64 a.heap.top) = true :=
      cond.trans (decide_eq_true (by omega))
    simp only [b, if_true] at run
    rw [if_pos eq]
    exact ⟨_, run.1, ⟨run.2, word_jump_keep cpu.heapBase, word_jump_keep cpu.headBase,
      word_jump_keep cpu.blockOffset, word_jump_keep cpu.blockOrder, word_jump_keep cpu.top⟩, rfl⟩
  · have b : Condition.holds .ge (BitVec.ofNat 64 order) (BitVec.ofNat 64 a.heap.top) = false :=
      cond.trans (decide_eq_false (by omega))
    simp only [b, Bool.false_eq_true, if_false] at run
    rw [if_neg eq]
    exact ⟨_, run.1, ⟨run.2, word_skip_keep cpu.heapBase, word_skip_keep cpu.headBase,
      word_skip_keep cpu.blockOffset, word_skip_keep cpu.blockOrder, word_skip_keep cpu.top⟩, rfl⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem buddy_flag {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {offset order : Nat} {anchor buddy : Block} {history : List Merge}
    (cpu : LoopCPU (a := a) load s 72 offset order)
    (h : History a.heap anchor offset order history)
    (view : stateBytes (bytes a s) (buffers load.actualEntry a) =
      applyWrites (prefixWrites a.heap anchor history) (stateBytes (bytes a a.initial) (buffers load.actualEntry a)))
    (member : buddy ∈ a.heap.blocks) (atBuddy : buddy.offset = buddyOffset offset order) :
    let p := buffers load.actualEntry a
    let site := if buddy.free then 90 else 152
    ∃ t, Tracked p.entry (basicProbe p a.heap.start buddy.offset) s t ∧
      ProbeCPU (a := a) load t site offset order ∧ t.mem = s.mem := by
  dsimp only
  let p := buffers load.actualEntry a
  let b := p.entry
  let d := a.heap.start+buddy.offset
  let u := regStep b 72 s 15 1
  let v := regStep b 74 u 15 (BitVec.ofNat 64 (blockBytes order))
  let w := regStep b 78 v 15 (BitVec.ofNat 64 (buddyOffset offset order))
  let x := regStep b 80 w 16 (ptr p d)
  let val : Nat := if buddy.free then 1 else 0
  let y := regStep b 84 x 14 (BitVec.ofNat 64 val)
  have a1 := one_addi entry (src := 0) (dst := 15) cpu.atSite (by decide)
    (by decide) (by decide) 0 (by rfl) 1 rfl
  have a2 := one_sll entry (off := 74) (lhs := 15) (rhs := 5) (dst := 15) a1.2 (by decide)
    (by decide) (by decide) (by decide) 1 _ (word_set (by decide) 1)
    (word_set_keep cpu.blockOrder (by decide)) rfl
  have k := Nat.lt_of_le_of_lt h.aligned.orderBound a.heap.maximum
  have step2 : Tracked b [plain p 74] u v ∧ At (a := a) load v 78 := by
    simpa only [shift_one_pow order k] using a2
  have offsetV : HasWord v 10 (BitVec.ofNat 64 offset) :=
    word_set_keep (word_set_keep cpu.blockOffset (by decide)) (by decide)
  have a3 := one_xor entry (off := 78) (lhs := 15) (rhs := 10) (dst := 15) step2.2 (by decide)
    (by decide) (by decide) (by decide) _ _ (word_set (by decide) _) offsetV rfl
  have xorForm : BitVec.ofNat 64 (blockBytes order) ^^^ BitVec.ofNat 64 offset =
      BitVec.ofNat 64 (buddyOffset offset order) := by
    rw [BitVec.xor_comm, xor_word, ← buddy_eq_xor h.aligned.aligned]
  have step3 : Tracked b [plain p 78] v w ∧ At (a := a) load w 80 := by simpa only [xorForm] using a3
  have heapW : HasWord w 17 (ptr p a.heap.start) :=
    word_set_keep (word_set_keep (word_set_keep cpu.heapBase (by decide)) (by decide)) (by decide)
  have offW : HasWord w 15 (BitVec.ofNat 64 (buddyOffset offset order)) := word_set (by decide) _
  have a4 := one_add entry (off := 80) (lhs := 17) (rhs := 15) (dst := 16) step3.2 (by decide)
    (by decide) (by decide) (by decide) _ _ heapW offW rfl
  have step4 : Tracked b [plain p 80] w x ∧ At (a := a) load x 84 := by
    simpa only [ptr_add, ← atBuddy] using a4
  have buddyX : HasWord x 16 (ptr p d) := word_set (by decide) _
  have obs84 : observe (address b 84) 84 x = readEvent p 84 (ptr p (d+4)) 4 := by
    have addrX : reg x .x16 = ptr p d := reg_value buddyX (by decide)
    change (⟨address b 84, fetchWidth (address b 84) 84, [(.read, reg x .x16+4, 4)]⟩ : Event) = _
    rw [addrX]
    exact congrArg (fun addr => (⟨address b 84, fetchWidth (address b 84) 84, [(.read, addr, 4)]⟩ : Event))
      (ptr_add p d 4)
  have flags : readLE (stateBytes (bytes a x) p) (d+4) 4 = val := by
    have mem : bytes a x = bytes a s := bytes_mem_congr rfl
    rw [mem, view]
    exact (history_header h member atBuddy 4 (by decide)).trans (a.heap.headers buddy member).2.2.2.2.2
  have bounds := block_bounds a.heap member
  have align := a.heap.startAligned
  have a5 := load_state4 entry (off := 84) (src := 16) (dst := 14) (d := d+4) step4.2 (by decide)
    (by decide) (by decide) buddyX 4 rfl (add_immediate p d 4 4 rfl)
    (by dsimp [d]; omega) (by dsimp [d]; omega) flags obs84
  have a6 := one_branch entry (off := 88) (target := 152) (lhs := 14) (rhs := 0) a5.2
    (by decide) .eq 64 (BitVec.ofNat 64 val) 0 (by decide) (by decide)
    (word_set (by decide) _) (by rfl) rfl
    (pc_relative b (off := 88) (dest := 152) _ (by decide)) (by decide)
  have pre := tracked_append a1.1 <| tracked_append step2.1 <| tracked_append step3.1 <|
    tracked_append step4.1 a5.1
  have keep {r : Nat} {v : Address} (h : HasWord s r v)
      (h15 : xreg r ≠ .x15) (h16 : xreg r ≠ .x16) (h14 : xreg r ≠ .x14) : HasWord y r v :=
    word_set_keep (word_set_keep (word_set_keep (word_set_keep (word_set_keep h h15) h15) h15) h16) h14
  have buddyY : HasWord y 16 (ptr p (a.heap.start+buddyOffset offset order)) := by
    rw [← atBuddy]
    exact word_set_keep buddyX (by decide)
  have buddyOffY : HasWord y 15 (BitVec.ofNat 64 (buddyOffset offset order)) :=
    word_set_keep (word_set_keep offW (by decide)) (by decide)
  change ∃ t, Tracked p.entry (basicProbe p a.heap.start buddy.offset) s t ∧
    ProbeCPU (a := a) load t (if buddy.free then 90 else 152) offset order ∧ t.mem = s.mem
  cases bf : buddy.free
  · have test : Condition.holds .eq (BitVec.ofNat 64 val) 0 = true := by simp [val, bf, Condition.holds]
    simp only [test, if_true] at a6
    exact ⟨_, tracked_append pre a6.1, ⟨⟨a6.2,
      word_jump_keep (keep cpu.heapBase (by decide) (by decide) (by decide)),
      word_jump_keep (keep cpu.headBase (by decide) (by decide) (by decide)),
      word_jump_keep (keep cpu.blockOffset (by decide) (by decide) (by decide)),
      word_jump_keep (keep cpu.blockOrder (by decide) (by decide) (by decide)),
      word_jump_keep (keep cpu.top (by decide) (by decide) (by decide))⟩,
      word_jump_keep buddyOffY, word_jump_keep buddyY⟩, rfl⟩
  · have test : Condition.holds .eq (BitVec.ofNat 64 val) 0 = false := by simp [val, bf, Condition.holds]
    simp only [test, Bool.false_eq_true, if_false] at a6
    exact ⟨_, tracked_append pre a6.1, ⟨⟨a6.2,
      word_skip_keep (keep cpu.heapBase (by decide) (by decide) (by decide)),
      word_skip_keep (keep cpu.headBase (by decide) (by decide) (by decide)),
      word_skip_keep (keep cpu.blockOffset (by decide) (by decide) (by decide)),
      word_skip_keep (keep cpu.blockOrder (by decide) (by decide) (by decide)),
      word_skip_keep (keep cpu.top (by decide) (by decide) (by decide))⟩,
      word_skip_keep buddyOffY, word_skip_keep buddyY⟩, rfl⟩


theorem buddy_order {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    {s : RAMMachine} {offset order : Nat} {anchor buddy : Block} {history : List Merge}
    (cpu : ProbeCPU (a := a) load s 90 offset order)
    (h : History a.heap anchor offset order history)
    (view : stateBytes (bytes a s) (buffers load.actualEntry a) =
      applyWrites (prefixWrites a.heap anchor history) (stateBytes (bytes a a.initial) (buffers load.actualEntry a)))
    (member : buddy ∈ a.heap.blocks) (atBuddy : buddy.offset = buddyOffset offset order) :
    let p := buffers load.actualEntry a
    let site := if buddy.order = order then 98 else 152
    ∃ t, Tracked p.entry (orderProbe p a.heap.start buddy.offset) s t ∧
      ProbeCPU (a := a) load t site offset order ∧ t.mem = s.mem := by
  dsimp only
  let p := buffers load.actualEntry a
  let b := p.entry
  let d := a.heap.start+buddy.offset
  let u := regStep b 90 s 14 (BitVec.ofNat 64 buddy.order)
  have buddyAddr : HasWord s 16 (ptr p d) := by rw [show d = a.heap.start+buddyOffset offset order by rw [← atBuddy]]; exact cpu.buddyAddr
  have obs : observe (address b 90) 90 s = readEvent p 90 (ptr p d) 4 := by
    have rv : reg s .x16 = ptr p d := reg_value buddyAddr (by decide)
    change (⟨address b 90, fetchWidth (address b 90) 90, [(.read, reg s .x16, 4)]⟩ : Event) = _
    rw [rv]
    rfl
  have fit := block_bounds a.heap member
  have aligned := a.heap.startAligned
  have header : readLE (stateBytes (bytes a s) p) d 4 = buddy.order := by
    rw [view]
    simpa only [Nat.add_zero] using (history_header h member atBuddy 0 (by decide)).trans
      (a.heap.headers _ member).2.2.2.2.1
  have first := load_state4 entry (src := 16) (dst := 14) (d := d) cpu.atSite (by decide)
    (by decide) (by decide) buddyAddr 0 rfl (add_immediate p d 0 0 rfl)
    (by dsimp [d]; omega) (by dsimp [d]; omega) header obs
  have next := one_branch entry (off := 94) (target := 152) (lhs := 14) (rhs := 5) first.2
    (by decide) .ne 58 (BitVec.ofNat 64 buddy.order) (BitVec.ofNat 64 order)
    (by decide) (by decide) (word_set (by decide) _) (word_set_keep cpu.blockOrder (by decide)) rfl
    (pc_relative b (off := 94) (dest := 152) _ (by decide)) (by decide)
  have fit1 := (a.heap.headers _ member).2.1
  have fit2 := h.aligned.orderBound
  have max := a.heap.maximum
  have orderEq := word_eq (by omega : buddy.order < 2^64) (by omega : order < 2^64)
  by_cases equal : buddy.order = order
  · have br : Condition.holds .ne (BitVec.ofNat 64 buddy.order) (BitVec.ofNat 64 order) = false :=
      decide_eq_false (fun ne => ne (orderEq.mpr equal))
    simp only [br, Bool.false_eq_true, if_false] at next
    rw [if_pos equal]
    exact ⟨_, tracked_append first.1 next.1, ⟨⟨next.2,
      word_skip_keep (word_set_keep cpu.heapBase (by decide)),
      word_skip_keep (word_set_keep cpu.headBase (by decide)),
      word_skip_keep (word_set_keep cpu.blockOffset (by decide)),
      word_skip_keep (word_set_keep cpu.blockOrder (by decide)),
      word_skip_keep (word_set_keep cpu.top (by decide))⟩,
      word_skip_keep (word_set_keep cpu.buddyWord (by decide)),
      word_skip_keep (word_set_keep cpu.buddyAddr (by decide))⟩, rfl⟩
  · have br : Condition.holds .ne (BitVec.ofNat 64 buddy.order) (BitVec.ofNat 64 order) = true :=
      decide_eq_true (fun eq => equal (orderEq.mp eq))
    simp only [br, if_true] at next
    rw [if_neg equal]
    exact ⟨_, tracked_append first.1 next.1, ⟨⟨next.2,
      word_jump_keep (word_set_keep cpu.heapBase (by decide)),
      word_jump_keep (word_set_keep cpu.headBase (by decide)),
      word_jump_keep (word_set_keep cpu.blockOffset (by decide)),
      word_jump_keep (word_set_keep cpu.blockOrder (by decide)),
      word_jump_keep (word_set_keep cpu.top (by decide))⟩,
      word_jump_keep (word_set_keep cpu.buddyWord (by decide)),
      word_jump_keep (word_set_keep cpu.buddyAddr (by decide))⟩, rfl⟩

end Quic.HeapFree.RISCV64
