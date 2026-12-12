import Proofs.QuicHeapAllocARM64Successor
import Proofs.QuicHeapAllocARM64Bytes
import Proofs.QuicHeapAllocARM64Scope

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline

def takeTrace (p : Buffers) (start k offset next : Nat) : List Event :=
  unlinkPrefix p (p.state + BitVec.ofNat 64 (headField k))
    (p.state + BitVec.ofNat 64 (start + offset + 8)) ++
    (if next = noBlock then [] else
      [plain p.entry 31, ⟨pcAt p.entry 32, 4,
        some (.write, p.state + BitVec.ofNat 64 (start + next + 16), 8)⟩])

def takeWrites (start k next : Nat) : List Write :=
  ⟨headField k, 8, next⟩ ::
    (if next = noBlock then [] else [⟨start + next + 16, 8, noBlock⟩])

structure TakeFrame (s t : State) : Prop where
  live : t.status = s.status
  sp : t.sp = s.sp
  vectors : t.vregs = s.vregs
  regs : ∀ r : BitVec 5, r ≠ 1 → r ≠ 8 → r ≠ 15 → reg t r = reg s r
  raw : t.regs.read 31 = s.regs.read 31

set_option maxHeartbeats 1500000 in
theorem unlink_reference {p : Buffers} {s : State} {n want order offset : Nat}
    (heap : Heap (stateBytes (bytes s.mem) p) p.extent)
    (choice : select (stateBytes (bytes s.mem) p) (blockBytes heap.top) n = some (want, order, offset))
    (leases : Leases p image.length 0) (img : HasImage p.entry s.mem)
    (live : s.status = .Running) (pc : s.pc = pcAt p.entry 24)
    (s0 : reg s 0 = p.state) (s9 : reg s 9 = BitVec.ofNat 64 order)
    (s12 : reg s 12 = p.state + 968) (s13 : reg s 13 = BitVec.ofNat 64 noBlock)
    (s14 : reg s 14 = BitVec.ofNat 64 offset)
    (readable : ∀ a w, inside p.stateRegion a w → s.mem.canRead a w = true)
    (writable : ∀ a w, inside p.stateRegion a w → s.mem.canWrite a w = true) :
    let next := readLE (stateBytes (bytes s.mem) p) (heap.start + offset + 8) 8
    let trace := takeTrace p heap.start order offset next
    ∃ t, Steps p.entry trace s t ∧ t.pc = pcAt p.entry 33 ∧ HasImage p.entry t.mem ∧
      bytes t.mem = ((takeWrites heap.start order next).map (relocate p)).foldl
        (fun m w => w.apply m) (bytes s.mem) ∧
      reg t 8 = p.state + BitVec.ofNat 64 heap.start ∧
      reg t 1 = p.state + BitVec.ofNat 64 (heap.start + offset) ∧
      TakeFrame s t ∧
      (∀ a w, t.mem.canWrite a w = s.mem.canWrite a w) ∧
      (∀ a w, s.mem.canRead a w = true → t.mem.canRead a w = true) ∧
      ∀ event ∈ trace, permitted p image.length 0 event := by
  dsimp only
  let mem := stateBytes (bytes s.mem) p
  let next := readLE mem (heap.start + offset + 8) 8
  have v := leases.valid p.stateRegion (by simp)
  have extent : fixedBytes ≤ p.extent := by have room := heap.containsHeap; omega
  obtain ⟨_, _, _, hi, headWord, present⟩ := selection_bounds choice
  have headNotNone : readLE mem (headField order) 8 ≠ noBlock := by rwa [headWord] at present
  obtain ⟨hs, listHead⟩ := selected_free heap hi headNotNone
  rw [← headWord] at hs listHead
  have ⟨_, chosenFit⟩ := offset_free_bounds heap hs
  have startFit : 944 + 8 ≤ p.extent := by unfold fixedBytes at extent; omega
  have nextFit : heap.start + offset + 8 + 8 ≤ p.extent := by omega
  have headFit := Nat.le_trans (head_fits hi) extent
  have readStart : s.mem.read64 (p.state + 944) = BitVec.ofNat 64 heap.start := by
    have h := state_word s.mem p v startFit
    change readLE mem heapOffsetField 8 = _ at h
    rw [heap.startWord] at h
    rw [h]
    exact (BitVec.eq_of_toNat_eq (by simp))
  have headAddr : headPtr s = p.state + BitVec.ofNat 64 (headField order) := by
    unfold headPtr headField
    rw [s12, s9, BitVec.add_assoc, BitVec.shiftLeft_eq_mul_twoPow]
    congr 1
    change BitVec.ofNat 64 968 + BitVec.ofNat 64 order * BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  have nextAddr : p.state + s.mem.read64 (p.state + 944) + reg s 14 + 8 =
      p.state + BitVec.ofNat 64 (heap.start + offset + 8) := by
    rw [s14, readStart]
    change p.state + BitVec.ofNat 64 heap.start + BitVec.ofNat 64 offset + BitVec.ofNat 64 8 = _
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have nextWord : (s.mem.read64 (p.state + BitVec.ofNat 64 (heap.start + offset + 8))).toNat = next :=
    (state_word s.mem p v nextFit).symm
  have nextSmall : next < 2^64 := by rw [← nextWord]; exact BitVec.isLt _
  have readNext : s.mem.read64 (p.state + BitVec.ofNat 64 (heap.start + offset + 8)) = BitVec.ofNat 64 next := by
    apply BitVec.eq_of_toNat_eq
    rw [nextWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nextSmall]
  have headScope := stateFits leases headFit (by decide : 0 < 8)
  have nextScope := stateFits leases nextFit (by decide : 0 < 8)
  have startScope := stateFits leases startFit (by decide : 0 < 8)
  obtain ⟨u, run, uPC, uMem, uImg, uLive, uSp, uVec, u1, u8, u15, uOther, raw⟩ :=
    unlink_prefix img live pc s0 (readable _ _ startScope)
      (by rw [nextAddr]; exact readable _ _ nextScope)
      (by rw [headAddr]; exact writable _ _ headScope)
      (leases_no_code leases (Or.inl (by rw [headAddr]; exact headScope)))
  rw [headAddr, nextAddr] at run
  rw [nextAddr, readNext, s13] at uPC
  rw [headAddr, nextAddr, readNext] at uMem
  rw [nextAddr, readNext] at u15
  rw [readStart, s14, BitVec.add_assoc, ← BitVec.ofNat_add] at u1
  rw [readStart] at u8
  have newHead : bytes u.mem =
      (relocate p ⟨headField order, 8, next⟩).apply (bytes s.mem) := by
    rw [uMem]
    have bridge := @state_write64_word p s.mem (headField order) next v headFit nextSmall
    exact bridge
  have headPermit : ∀ event ∈ unlinkPrefix p (p.state + BitVec.ofNat 64 (headField order))
      (p.state + BitVec.ofNat 64 (heap.start + offset + 8)), permitted p image.length 0 event := by
    intro event mem
    simp only [unlinkPrefix, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨codeFits leases ⟨24, by decide⟩, Or.inl startScope⟩
    · exact plain_permitted leases ⟨25, by decide⟩
    · exact plain_permitted leases ⟨26, by decide⟩
    · exact ⟨codeFits leases ⟨27, by decide⟩, Or.inl nextScope⟩
    · exact ⟨codeFits leases ⟨28, by decide⟩, Or.inl headScope⟩
    · exact plain_permitted leases ⟨29, by decide⟩
    · exact plain_permitted leases ⟨30, by decide⟩
  have uWritable (a : Word) (w : Nat) : u.mem.canWrite a w = s.mem.canWrite a w := by
    rw [uMem, writable_write64]
  have uReadable (a : Word) (w : Nat) (read : s.mem.canRead a w = true) :
      u.mem.canRead a w = true := by rw [uMem]; exact readable_write64 _ _ _ _ _ read
  change ∃ t, Steps p.entry (takeTrace p heap.start order offset next) s t ∧
      t.pc = pcAt p.entry 33 ∧ HasImage p.entry t.mem ∧
      bytes t.mem = ((takeWrites heap.start order next).map (relocate p)).foldl
        (fun m w => w.apply m) (bytes s.mem) ∧
      reg t 8 = p.state + BitVec.ofNat 64 heap.start ∧
      reg t 1 = p.state + BitVec.ofNat 64 (heap.start + offset) ∧
      TakeFrame s t ∧
      (∀ a w, t.mem.canWrite a w = s.mem.canWrite a w) ∧
      (∀ a w, s.mem.canRead a w = true → t.mem.canRead a w = true) ∧
      ∀ event ∈ takeTrace p heap.start order offset next, permitted p image.length 0 event
  by_cases empty : next = noBlock
  · simp only [takeTrace, takeWrites, if_pos empty, List.append_nil, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]
    rw [empty, if_pos rfl] at uPC
    exact ⟨u, run, uPC, uImg, newHead, u8, u1, ⟨uLive, uSp, uVec, uOther, raw⟩,
      uWritable, uReadable, headPermit⟩
  · have ne : BitVec.ofNat 64 next ≠ BitVec.ofNat 64 noBlock := by
      intro eq
      have nat := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nextSmall,
        Nat.mod_eq_of_lt (by decide : noBlock < 2^64)] at nat
      exact empty nat
    rw [if_neg ne] at uPC
    obtain ⟨member, _⟩ := next_free heap listHead empty
    have ⟨_, prevFit⟩ := offset_free_bounds heap member
    have prevRoom : heap.start + next + 16 + 8 ≤ p.extent := by
      change heap.start + next + 24 ≤ p.extent at prevFit
      omega
    have prevScope := stateFits leases (off := heap.start + next + 16) prevRoom (by decide : 0 < 8)
    have prevAddr : successorPrev u = p.state + BitVec.ofNat 64 (heap.start + next + 16) := by
      unfold successorPrev
      rw [u8, u15]
      change p.state + BitVec.ofNat 64 heap.start + BitVec.ofNat 64 next + BitVec.ofNat 64 16 = _
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    obtain ⟨t, clear, tPC, tMem, tImg, tLive, tSp, tVec, tOther, rawT⟩ :=
      @clear_successor_prev p u uImg (uLive.trans live)
        (by exact uPC) (by rw [prevAddr, uWritable]; exact writable _ _ prevScope)
        (leases_no_code leases (Or.inl (by rw [prevAddr]; exact prevScope)))
    have sentinel : reg u 13 = BitVec.ofNat 64 noBlock :=
      (uOther 13 (by decide) (by decide) (by decide)).trans s13
    rw [prevAddr] at clear
    rw [prevAddr, sentinel] at tMem
    have newBytes : bytes t.mem =
        (relocate p ⟨heap.start + next + 16, 8, noBlock⟩).apply (bytes u.mem) := by
      rw [tMem]
      have bridge := @state_write64_word p u.mem (heap.start + next + 16) noBlock v prevRoom (by decide)
      exact bridge
    simp only [takeTrace, takeWrites, if_neg empty, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]
    refine ⟨t, steps_append run clear, tPC, tImg, newBytes.trans (congrArg _ newHead),
      (tOther 8 (by decide)).trans u8, (tOther 1 (by decide)).trans u1, ?_, ?_, ?_, ?_⟩
    · exact ⟨tLive.trans uLive, tSp.trans uSp, tVec.trans uVec,
        fun r o1 o8 o15 => (tOther r o15).trans (uOther r o1 o8 o15), rawT.trans raw⟩
    · intro a w
      rw [tMem, writable_write64, uWritable]
    · intro a w allowed
      rw [tMem]
      exact readable_write64 _ _ _ _ _ (uReadable a w allowed)
    · intro event seen
      rw [List.mem_append] at seen
      rcases seen with first | second
      · exact headPermit event first
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at second
        rcases second with rfl | rfl
        · exact plain_permitted leases ⟨31, by decide⟩
        · exact ⟨codeFits leases ⟨32, by decide⟩, Or.inl prevScope⟩

end Quic.HeapAlloc.ARM64
