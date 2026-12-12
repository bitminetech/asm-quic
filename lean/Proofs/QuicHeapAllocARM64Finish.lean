import Proofs.QuicHeapAllocARM64Allocate
import Proofs.QuicHeapAllocARM64Bytes
import Proofs.QuicHeapAllocARM64Scope

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline

def allocationWrites (block order used : Nat) : List Write :=
  [⟨block, 4, order⟩, ⟨block + 4, 4, 0⟩, ⟨960, 8, used + blockBytes order⟩]

set_option maxHeartbeats 1600000 in
theorem finish_reference {p : Buffers} {s : State} {block order used : Nat}
    (leases : Leases p image.length 0) (img : HasImage p.entry s.mem) (live : s.status = .Running)
    (pc : s.pc = pcAt p.entry 46) (state : reg s 0 = p.state) (out : reg s 2 = p.payload)
    (blockReg : reg s 1 = p.state + BitVec.ofNat 64 block)
    (capReg : reg s 10 = BitVec.ofNat 64 (blockBytes order)) (orderReg : reg s 11 = BitVec.ofNat 64 order)
    (lower : fixedBytes ≤ block) (fit : block + 16 ≤ p.extent) (small : order < 64)
    (usedWord : readLE (stateBytes (bytes s.mem) p) 960 8 = used)
    (readable : ∀ v w, inside p.stateRegion v w → s.mem.canRead v w = true)
    (writable : ∀ v w, inside p.stateRegion v w ∨ inside p.payloadRegion v w → s.mem.canWrite v w = true) :
    let output : Write := ⟨p.payload.toNat, 8, block + 16⟩
    let beforeResult := ((allocationWrites block order used).map (relocate p)).foldl
      (fun m w => w.apply m) (bytes s.mem)
    let events := allocationTail p (p.state + BitVec.ofNat 64 block)
    ∃ t, Steps p.entry events s t ∧ t.pc = reg s 30 ∧ reg t 0 = 0 ∧
      bytes t.mem = output.apply beforeResult ∧
      t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧ t.regs.read 31 = s.regs.read 31 ∧
      (∀ r : BitVec 5, r ≠ 0 → r ≠ 1 → r ≠ 9 → reg t r = reg s r) ∧
      ∀ e ∈ events, permitted p image.length 0 e := by
  dsimp only
  let blockAddr := p.state + BitVec.ofNat 64 block
  let second := p.state + BitVec.ofNat 64 (block+4)
  have secondEq : blockAddr + 4 = second := by
    unfold blockAddr second
    rw [BitVec.add_assoc]
    exact congrArg (p.state + ·) (BitVec.ofNat_add (n := 64) block 4).symm
  have secondEq' : p.state + BitVec.ofNat 64 block + 4 = second := secondEq
  have v := leases.valid p.stateRegion (by simp)
  have fitFirst : block + 4 ≤ p.extent := by omega
  have fitSecond : block + 4 + 4 ≤ p.extent := by omega
  have fitUsed : 960 + 8 ≤ p.extent := by unfold fixedBytes at lower; omega
  have locFirst := stateFits leases fitFirst (by decide : 0 < 4)
  have locSecond := stateFits leases fitSecond (by decide : 0 < 4)
  have locUsed := stateFits leases fitUsed (by decide : 0 < 8)
  have locOut : inside p.payloadRegion p.payload 8 := ⟨Nat.le_refl _, Nat.le_refl _⟩
  obtain ⟨t, run, ret, zero, tMem, status, sp, vec, preserved, raw⟩ :=
    finish_allocation img live pc state out
      (by rw [blockReg]; exact writable _ _ (Or.inl locFirst))
      (by
        rw [blockReg, secondEq']
        exact writable _ _ (Or.inl locSecond))
      (readable _ _ locUsed) (writable _ _ (Or.inl locUsed)) (writable _ _ (Or.inr locOut))
      (leases_no_code leases (Or.inl (by rw [blockReg]; exact locFirst)))
      (leases_no_code leases (Or.inl (by rw [blockReg, secondEq']; exact locSecond)))
      (leases_no_code leases (Or.inl locUsed)) (leases_no_code leases (Or.inr locOut))
  rw [blockReg] at run
  have order32 : ((reg s 11).truncate 32) = BitVec.ofNat 32 order := by
    rw [orderReg]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  let first := s.mem.write32 blockAddr (BitVec.ofNat 32 order)
  have firstBytes : bytes first = (relocate p ⟨block, 4, order⟩).apply (bytes s.mem) :=
    @state_write32_word p s.mem block order v fitFirst (by omega)
  have headers : headerMemory s = first.write32 second 0 := by
    unfold headerMemory
    rw [order32, blockReg, secondEq']
  have headerBytes : bytes (headerMemory s) =
      ([⟨block, 4, order⟩, ⟨block+4, 4, 0⟩].map (relocate p)).foldl
        (fun m w => w.apply m) (bytes s.mem) := by
    rw [headers]
    change bytes (first.write32 (p.state + BitVec.ofNat 64 (block+4)) (BitVec.ofNat 32 0)) = _
    rw [@state_write32_word p first (block+4) 0 v fitSecond (by decide), firstBytes]
    rfl
  have usedLive : (headerMemory s).read64 (p.state+960) = BitVec.ofNat 64 used := by
    have liveWord := state_word (headerMemory s) p v fitUsed
    have readUnchanged := read_preserved_below (stateBytes (bytes s.mem) p)
      [⟨block, 4, order⟩, ⟨block+4, 4, 0⟩] 960 8 (by
        intro w listed
        unfold fixedBytes at lower
        simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
        rcases listed with rfl | rfl <;> dsimp only <;> omega)
    rw [headerBytes, relocate_writes, readUnchanged, usedWord] at liveWord
    have rep : used = ((headerMemory s).read64 (p.state + 960)).toNat := liveWord
    rw [rep]
    simp
  have usedAddress : (p.state + 960).toNat = p.state.toNat + 960 :=
    offset_nat v (d := 960) (w := 8) fitUsed (by decide)
  have usedFit : (p.state+960).toNat + 8 ≤ 2^64 :=
    fits_top leases (Or.inl locUsed)
  have resultWord : p.state + BitVec.ofNat 64 block - p.state + 16 = BitVec.ofNat 64 (block+16) := by
    rw [BitVec.add_comm p.state, BitVec.add_sub_cancel, BitVec.ofNat_add]
    rfl
  have payloadFit : p.payload.toNat + 8 ≤ 2^64 := leases.valid p.payloadRegion (by simp)
  have eqBytes : bytes t.mem =
      (⟨p.payload.toNat, 8, block+16⟩ : Write).apply
        (((allocationWrites block order used).map (relocate p)).foldl (fun m w => w.apply m)
          (bytes s.mem)) := by
    rw [tMem, usedLive, blockReg, capReg, resultWord, ← BitVec.ofNat_add]
    rw [write64_nat _ p.payload _ payloadFit, write64_nat _ (p.state+960) _ usedFit,
      usedAddress, headerBytes]
    rfl
  refine ⟨t, run, ret, zero, eqBytes, status, sp, vec, raw, preserved, ?_⟩
  intro event seen
  simp only [allocationTail, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨codeFits leases ⟨46, by decide⟩, Or.inl locFirst⟩
  · exact ⟨codeFits leases ⟨47, by decide⟩, Or.inl (show inside p.stateRegion (blockAddr + 4) 4 by rw [secondEq]; exact locSecond)⟩
  · exact ⟨codeFits leases ⟨48, by decide⟩, Or.inl locUsed⟩
  · exact plain_permitted leases ⟨49, by decide⟩
  · exact ⟨codeFits leases ⟨50, by decide⟩, Or.inl locUsed⟩
  · exact plain_permitted leases ⟨51, by decide⟩
  · exact plain_permitted leases ⟨52, by decide⟩
  · exact plain_permitted leases ⟨53, by decide⟩
  · exact ⟨codeFits leases ⟨55, by decide⟩, Or.inr locOut⟩
  · exact plain_permitted leases ⟨56, by decide⟩
  · exact plain_permitted leases ⟨57, by decide⟩

end Quic.HeapAlloc.ARM64
