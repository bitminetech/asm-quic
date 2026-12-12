import Proofs.QuicHeapAllocARM64Split
import Proofs.QuicHeapAllocARM64Scope
import Proofs.QuicHeapAllocARM64Bytes

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline

def splitList (want current : Nat) : List Nat :=
  ((List.range (current - want)).map (· + want)).reverse

theorem split_list_step {want current : Nat} (less : want < current) :
    splitList want current = (current-1) :: splitList want (current-1) := by
  unfold splitList
  rw [show current-want = (current-1-want)+1 by omega, List.range_succ, List.map_append,
    List.reverse_append]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, show current - 1 - want + want = current - 1 by omega]

def splitWrites (start offset k : Nat) : List Write :=
  let upper := offset + blockBytes k
  [⟨start + upper, 4, k⟩, ⟨start + upper + 4, 4, 1⟩,
   ⟨start + upper + 8, 8, noBlock⟩, ⟨start + upper + 16, 8, noBlock⟩,
   ⟨headField k, 8, upper⟩]

def splitEvents (p : Buffers) (start offset k : Nat) : List Event :=
  let block := p.state + BitVec.ofNat 64 (start + offset + blockBytes k)
  [plain p.entry 33, plain p.entry 34, plain p.entry 35, plain p.entry 36,
   plain p.entry 37, plain p.entry 38,
   ⟨pcAt p.entry 39, 4, some (.write, block, 4)⟩, plain p.entry 40,
   ⟨pcAt p.entry 41, 4, some (.write, block + 4, 4)⟩,
   ⟨pcAt p.entry 42, 4, some (.write, block + 8, 8)⟩,
   ⟨pcAt p.entry 43, 4, some (.write, block + 16, 8)⟩,
   ⟨pcAt p.entry 44, 4, some (.write, p.state + BitVec.ofNat 64 (headField k), 8)⟩,
   plain p.entry 45]

structure SplitHead (p : Buffers) (s : State) (start offset want current : Nat) : Prop where
  pc : s.pc = pcAt p.entry 33
  live : s.status = .Running
  image : HasImage p.entry s.mem
  start : reg s 8 = p.state + BitVec.ofNat 64 start
  offset : reg s 14 = BitVec.ofNat 64 offset
  order : reg s 9 = BitVec.ofNat 64 current
  capacity : reg s 10 = BitVec.ofNat 64 (blockBytes current)
  target : reg s 11 = BitVec.ofNat 64 want
  lists : reg s 12 = p.state + 968
  sentinel : reg s 13 = BitVec.ofNat 64 noBlock

theorem shift_block {k : Nat} (positive : 0 < k) (bound : k < 64) :
    BitVec.ofNat 64 (blockBytes k) >>> (1 : Nat) = BitVec.ofNat 64 (blockBytes (k-1)) := by
  apply BitVec.eq_of_toNat_eq
  have smallK : blockBytes k < 2^64 := by have h := block_max bound; omega
  have smallJ : blockBytes (k-1) < 2^64 := by
    have h := block_max (show k-1 < 64 by omega)
    omega
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt smallK, BitVec.toNat_ofNat, Nat.mod_eq_of_lt smallJ]
  have twice := block_double (k-1)
  rw [show k-1+1 = k by omega] at twice
  rw [twice]
  omega

theorem split_coordinates {p : Buffers} {s : State} {start offset want current : Nat}
    (h : SplitHead p s start offset want current) (lo : want < current) (bound : current < 64) :
    splitOrder s = BitVec.ofNat 64 (current-1) ∧
    splitSize s = BitVec.ofNat 64 (blockBytes (current-1)) ∧
    splitOffset s = BitVec.ofNat 64 (offset + blockBytes (current-1)) ∧
    splitBlock s = p.state + BitVec.ofNat 64 (start + offset + blockBytes (current-1)) ∧
    splitHead s = p.state + BitVec.ofNat 64 (headField (current-1)) := by
  have positive : 0 < current := by omega
  have k : splitOrder s = BitVec.ofNat 64 (current-1) := by
    unfold splitOrder
    rw [h.order]
    rw [show current = (current-1)+1 by omega, BitVec.ofNat_add]
    have same : current - 1 + 1 - 1 = current - 1 := by omega
    rw [same]
    exact BitVec.add_sub_cancel _ _
  have size : splitSize s = BitVec.ofNat 64 (blockBytes (current-1)) := by
    unfold splitSize
    rw [h.capacity]
    exact shift_block positive bound
  have offsetEq : splitOffset s = BitVec.ofNat 64 (offset + blockBytes (current-1)) := by
    unfold splitOffset
    rw [h.offset, size, BitVec.ofNat_add]
  refine ⟨k, size, offsetEq, ?_, ?_⟩
  · unfold splitBlock
    rw [h.start, offsetEq, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  · unfold splitHead headField
    rw [h.lists, k, BitVec.add_assoc, BitVec.shiftLeft_eq_mul_twoPow]
    congr 1
    change BitVec.ofNat 64 968 + BitVec.ofNat 64 (current-1) * BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]

structure SplitFrame (s t : State) : Prop where
  live : t.status = s.status
  sp : t.sp = s.sp
  vectors : t.vregs = s.vregs
  regs : ∀ r : BitVec 5, r ≠ 9 → r ≠ 10 → r ≠ 15 → r ≠ 16 → r ≠ 17 → reg t r = reg s r
  raw : t.regs.read 31 = s.regs.read 31
  writable : ∀ a w, t.mem.canWrite a w = s.mem.canWrite a w
  readable : ∀ a w, s.mem.canRead a w = true → t.mem.canRead a w = true

set_option maxHeartbeats 1600000 in
theorem split_reference_once {p : Buffers} {s : State} {mem : Bytes} {offset want current order : Nat}
    (heap : Heap mem p.extent) (member : ⟨offset, order, true⟩ ∈ heap.blocks)
    (leases : Leases p image.length 0) (head : SplitHead p s heap.start offset want current)
    (minimum : minimumOrder ≤ want) (more : want < current) (before : current ≤ order)
    (high : order < 64) (writable : ∀ a w, inside p.stateRegion a w → s.mem.canWrite a w = true) :
    let k := current - 1
    ∃ t, Steps p.entry (splitEvents p heap.start offset k) s t ∧
      SplitHead p t heap.start offset want k ∧ SplitFrame s t ∧
      bytes t.mem = ((splitWrites heap.start offset k).map (relocate p)).foldl
        (fun m w => w.apply m) (bytes s.mem) ∧
      ∀ event ∈ splitEvents p heap.start offset k, permitted p image.length 0 event := by
  dsimp only
  let k := current - 1
  let upper := offset + blockBytes k
  let dest := heap.start + offset + blockBytes k
  have bound : current < 64 := by omega
  have kBound : k < 64 := by omega
  have ⟨orderEq, sizeEq, offsetEq, blockEq, headEq⟩ := split_coordinates head more bound
  have ⟨_, room⟩ := split_fits heap member (show minimumOrder ≤ k by omega) (show k < order by omega)
  have fit24 : dest + 24 ≤ p.extent := by change heap.start + offset + blockBytes k + 24 ≤ p.extent; omega
  have extent : fixedBytes ≤ p.extent := by have lim := heap.containsHeap; omega
  have fitHead := Nat.le_trans (head_fits kBound) extent
  have fit4 : dest + 4 ≤ p.extent := by omega
  have fit8 : (dest + 4) + 4 ≤ p.extent := by omega
  have fit16 : (dest + 8) + 8 ≤ p.extent := by omega
  have word4 : splitBlock s = p.state + BitVec.ofNat 64 dest := blockEq
  have word8 : splitBlock s + 4 = p.state + BitVec.ofNat 64 (dest + 4) := by
    rw [word4, BitVec.add_assoc]
    exact congrArg (p.state + ·) (BitVec.ofNat_add (n := 64) dest 4).symm
  have word16 : splitBlock s + 8 = p.state + BitVec.ofNat 64 (dest + 8) := by
    rw [word4, BitVec.add_assoc]
    exact congrArg (p.state + ·) (BitVec.ofNat_add (n := 64) dest 8).symm
  have word24 : splitBlock s + 16 = p.state + BitVec.ofNat 64 (dest + 16) := by
    rw [word4, BitVec.add_assoc]
    exact congrArg (p.state + ·) (BitVec.ofNat_add (n := 64) dest 16).symm
  have loc4 := stateFits leases fit4 (by decide : 0 < 4)
  have loc8 := stateFits leases fit8 (by decide : 0 < 4)
  have loc16 := stateFits leases fit16 (by decide : 0 < 8)
  have loc24 := stateFits leases (off := dest + 16) (width := 8) (by omega : dest + 16 + 8 ≤ p.extent) (by decide : 0 < 8)
  have locHead := stateFits leases fitHead (by decide : 0 < 8)
  have ne : reg s 9 ≠ reg s 11 := by
    rw [head.order, head.target]
    intro same
    have nat := congrArg BitVec.toNat same
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show want < 2^64 by omega),
      Nat.mod_eq_of_lt (show current < 2^64 by omega)] at nat
    omega
  obtain ⟨t, run, pc, tMem, img, live, sp, vectors, newOrder, newSize, regs, raw⟩ :=
    split_once head.image head.live head.pc ne
      (by rw [word4]; exact writable _ _ loc4) (by rw [word8]; exact writable _ _ loc8)
      (by rw [word16]; exact writable _ _ loc16) (by rw [word24]; exact writable _ _ loc24)
      (by rw [headEq]; exact writable _ _ locHead)
      (leases_no_code leases (Or.inl (by rw [word4]; exact loc4)))
      (leases_no_code leases (Or.inl (by rw [word8]; exact loc8)))
      (leases_no_code leases (Or.inl (by rw [word16]; exact loc16)))
      (leases_no_code leases (Or.inl (by rw [word24]; exact loc24)))
      (leases_no_code leases (Or.inl (by rw [headEq]; exact locHead)))
  have keep (r : BitVec 5) (ne9 : r ≠ 9) (ne10 : r ≠ 10) (ne15 : r ≠ 15)
      (ne16 : r ≠ 16) (ne17 : r ≠ 17) : reg t r = reg s r := regs r ne9 ne10 ne15 ne16 ne17
  refine ⟨t, ?_, ⟨pc, live.trans head.live, img, ?_, ?_, newOrder.trans orderEq, newSize.trans sizeEq,
    ?_, ?_, ?_⟩, ⟨live, sp, vectors, regs, raw, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [splitTrace, splitEvents, blockEq, headEq] using run
  · exact (keep 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans head.start
  · exact (keep 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans head.offset
  · exact (keep 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans head.target
  · exact (keep 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans head.lists
  · exact (keep 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans head.sentinel
  · intro a w
    rw [tMem]
    simp only [splitMemory, writable_write64, writable_write32]
  · intro a w allowed
    rw [tMem]
    unfold splitMemory
    exact readable_write64 _ _ _ _ _ (readable_write64 _ _ _ _ _
      (readable_write64 _ _ _ _ _ (readable_write32 _ _ _ _ _ (readable_write32 _ _ _ _ _ allowed))))
  · have v := leases.valid p.stateRegion (by simp)
    have ub : upper < 2^64 := by
      change p.state.toNat + p.extent ≤ 2^64 at v
      change heap.start + offset + blockBytes k + 24 ≤ p.extent at fit24
      dsimp only [upper]
      omega
    rw [tMem]
    dsimp only [splitMemory]
    rw [orderEq, word24, word16, word8, word4, headEq, offsetEq, head.sentinel]
    have truncateOrder : (BitVec.ofNat 64 k).setWidth 32 = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2^64 by omega)]
    rw [truncateOrder, show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl]
    simp only [splitWrites, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [@state_write64_word p _ (headField k) upper v fitHead ub,
      @state_write64_word p _ (dest + 16) noBlock v fit24 (by decide),
      @state_write64_word p _ (dest + 8) noBlock v fit16 (by decide),
      @state_write32_word p _ (dest + 4) 1 v fit8 (by decide),
      @state_write32_word p _ (dest) k v fit4 (by omega)]
    simp only [dest, upper, k, Nat.add_assoc]
  · intro event seen
    simp only [splitEvents, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact plain_permitted leases ⟨33, by decide⟩
    · exact plain_permitted leases ⟨34, by decide⟩
    · exact plain_permitted leases ⟨35, by decide⟩
    · exact plain_permitted leases ⟨36, by decide⟩
    · exact plain_permitted leases ⟨37, by decide⟩
    · exact plain_permitted leases ⟨38, by decide⟩
    · exact ⟨codeFits leases ⟨39, by decide⟩, Or.inl loc4⟩
    · exact plain_permitted leases ⟨40, by decide⟩
    · exact ⟨codeFits leases ⟨41, by decide⟩, Or.inl (by change inside p.stateRegion (p.state + BitVec.ofNat 64 dest + 4) _; rw [← word4, word8]; exact loc8)⟩
    · exact ⟨codeFits leases ⟨42, by decide⟩, Or.inl (by change inside p.stateRegion (p.state + BitVec.ofNat 64 dest + 8) _; rw [← word4, word16]; exact loc16)⟩
    · exact ⟨codeFits leases ⟨43, by decide⟩, Or.inl (by change inside p.stateRegion (p.state + BitVec.ofNat 64 dest + 16) _; rw [← word4, word24]; exact loc24)⟩
    · exact ⟨codeFits leases ⟨44, by decide⟩, Or.inl locHead⟩
    · exact plain_permitted leases ⟨45, by decide⟩

def allSplitEvents (p : Buffers) (start offset want current : Nat) : List Event :=
  (splitList want current).flatMap (splitEvents p start offset) ++ [plain p.entry 33, plain p.entry 34]

def allSplitWrites (start offset want current : Nat) : List Write :=
  (splitList want current).flatMap (splitWrites start offset)

theorem split_frame_trans {s u t : State} (left : SplitFrame s u) (right : SplitFrame u t) :
    SplitFrame s t :=
  ⟨right.live.trans left.live, right.sp.trans left.sp, right.vectors.trans left.vectors,
   (fun r j k a b c => (right.regs r j k a b c).trans (left.regs r j k a b c)),
   right.raw.trans left.raw, (fun a w => (right.writable a w).trans (left.writable a w)),
   fun a w allow => right.readable a w (left.readable a w allow)⟩

set_option maxHeartbeats 1800000 in
theorem split_reference {p : Buffers} {s : State} {mem : Bytes} {offset want current order : Nat}
    (heap : Heap mem p.extent) (member : ⟨offset, order, true⟩ ∈ heap.blocks)
    (leases : Leases p image.length 0) (head : SplitHead p s heap.start offset want current)
    (minimum : minimumOrder ≤ want) (more : want ≤ current) (before : current ≤ order)
    (high : order < 64) (writable : ∀ a w, inside p.stateRegion a w → s.mem.canWrite a w = true) :
    ∃ t, Steps p.entry (allSplitEvents p heap.start offset want current) s t ∧
      t.pc = pcAt p.entry 46 ∧ HasImage p.entry t.mem ∧ SplitFrame s t ∧
      reg t 9 = BitVec.ofNat 64 want ∧ reg t 10 = BitVec.ofNat 64 (blockBytes want) ∧
      bytes t.mem = ((allSplitWrites heap.start offset want current).map (relocate p)).foldl
        (fun m w => w.apply m) (bytes s.mem) ∧
      ∀ event ∈ allSplitEvents p heap.start offset want current, permitted p image.length 0 event := by
  induction distance : current - want generalizing current s with
  | zero =>
    have eq : current = want := by omega
    subst current
    let t := (s.setPState (compareFlags (reg s 9) (reg s 11))).setPC (pcAt p.entry 46)
    have run := split_exit head.image head.live head.pc (head.order.trans head.target.symm)
    have frame : SplitFrame s t :=
      ⟨rfl, rfl, rfl, fun _ _ _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ allowed => allowed⟩
    refine ⟨t, ?_, rfl, head.image, frame, head.order, head.capacity, ?_, ?_⟩
    · simpa only [allSplitEvents, splitList, Nat.sub_self, List.range_zero, List.map_nil,
        List.reverse_nil, List.flatMap_nil, List.nil_append] using run
    · simp only [allSplitWrites, splitList, Nat.sub_self, List.range_zero, List.map_nil,
        List.reverse_nil, List.flatMap_nil, List.foldl_nil]
      rfl
    · intro event seen
      simp only [allSplitEvents, splitList, Nat.sub_self, List.range_zero, List.map_nil,
        List.reverse_nil, List.flatMap_nil, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl
      · exact plain_permitted leases ⟨33, by decide⟩
      · exact plain_permitted leases ⟨34, by decide⟩
  | succ count ih =>
    have less : want < current := by omega
    obtain ⟨u, first, newHead, frame, written, allowed⟩ :=
      split_reference_once heap member leases head minimum less before high writable
    obtain ⟨t, tail, pc, img, tFrame, order, cap, writes, permittedTail⟩ :=
      ih newHead (by omega) (by omega)
        (fun a w loc => (frame.writable a w).trans (writable a w loc)) (by omega)
    have eventEq : allSplitEvents p heap.start offset want current =
        splitEvents p heap.start offset (current - 1) ++ allSplitEvents p heap.start offset want (current-1) := by
      simp only [allSplitEvents, split_list_step less, List.flatMap_cons, List.append_assoc]
    have writesEq : allSplitWrites heap.start offset want current =
        splitWrites heap.start offset (current - 1) ++ allSplitWrites heap.start offset want (current-1) := by
      simp only [allSplitWrites, split_list_step less, List.flatMap_cons]
    rw [eventEq, writesEq]
    refine ⟨t, steps_append first tail, pc, img, split_frame_trans frame tFrame, order, cap, ?_, ?_⟩
    · rw [writes, List.map_append, List.foldl_append, written]
    · intro event seen
      rw [List.mem_append] at seen
      exact seen.elim (allowed event) (permittedTail event)

end Quic.HeapAlloc.ARM64
