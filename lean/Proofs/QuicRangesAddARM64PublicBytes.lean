import Proofs.QuicRangesAddARM64Permissions

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered

def AgreesAt (left right : Memory) (allowed : Word → Prop) : Prop :=
  ∀ a, allowed a → left.read8 a = right.read8 a

private theorem read64_agree_byte (left right : Memory) (base : Word)
    (equal : left.read64 base = right.read64 base) (i : Nat) (within : i < 8) :
    left.read8 (base + BitVec.ofNat 64 i) = right.read8 (base + BitVec.ofNat 64 i) := by
  rw [← read64_extract_byte _ _ _ within, ← read64_extract_byte _ _ _ within, equal]

private theorem read64_block (left right : Memory) (base : Word) (i : Nat) (within : i < 16)
    (lo : left.read64 base = right.read64 base)
    (hi : left.read64 (base + 8) = right.read64 (base + 8)) :
    left.read8 (base + BitVec.ofNat 64 i) = right.read8 (base + BitVec.ofNat 64 i) := by
  by_cases first : i < 8
  · exact read64_agree_byte _ _ _ lo i first
  · have ptr : base + BitVec.ofNat 64 i = (base+8) + BitVec.ofNat 64 (i-8) := by
      rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
        show 8 + (i - 8) = i by omega]
    rw [ptr]
    exact read64_agree_byte _ _ _ hi (i-8) (by omega)

private theorem request_public_bytes (left right : Memory) (l : Layout)
    (within : l.request.toNat + 24 ≤ 2^64)
    (same : requestAt (memoryBytes left) l.request.toNat =
      requestAt (memoryBytes right) l.request.toNat) :
    AgreesAt left right (requestLoan l).Contains := by
  rw [requestAt_machine _ _ within, requestAt_machine _ _ within] at same
  have lo := congrArg (fun v : Request => v.incoming.start) same
  have mid := congrArg (fun v : Request => v.incoming.stop) same
  have high := BitVec.eq_of_toNat_eq (congrArg Request.capacity same)
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at lo mid high
  intro a inside
  have bounds : l.request.toNat ≤ a.toNat ∧ a.toNat < l.request.toNat + 24 := inside
  let i := a.toNat - l.request.toNat
  have small : i < 24 := by dsimp [i]; omega
  have eq : a = l.request + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    have h : l.request.toNat + i < 2^64 := by omega
    have off : i < 2^64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt off]
    dsimp [i]
    omega
  rw [eq]
  by_cases first : i < 16
  · exact read64_block _ _ _ i first lo mid
  · have ptr : l.request + BitVec.ofNat 64 i =
        (l.request + 16) + BitVec.ofNat 64 (i-16) := by
      rw [BitVec.add_assoc, show (16 : Word) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add,
        show 16 + (i - 16) = i by omega]
    rw [ptr]
    exact read64_agree_byte _ _ _ high (i-16) (by omega)

private theorem active_public_bytes (left right : Memory) (base : Word) (count : Nat)
    (leftCount : RangesRemove.count (memoryBytes left) base.toNat = count)
    (rightCount : RangesRemove.count (memoryBytes right) base.toNat = count)
    (fits : base.toNat + RangesRemove.listSize count ≤ 2^64)
    (same : active (memoryBytes left) base.toNat = active (memoryBytes right) base.toNat) :
    ∀ a : Word, base.toNat + 8 ≤ a.toNat →
      a.toNat < base.toNat + RangesRemove.listSize count → left.read8 a = right.read8 a := by
  rw [active_machine _ _ (by simpa only [leftCount]), active_machine _ _ (by simpa only [rightCount])] at same
  have leftN := count_machine left base.toNat base.isLt
  have rightN := count_machine right base.toNat base.isLt
  rw [← leftN, ← rightN, leftCount, rightCount] at same
  intro a low high
  let off := a.toNat - (base.toNat + 8)
  let idx := off / 16
  let b := off % 16
  let slot := BitVec.ofNat 64 (RangesRemove.slotAddress base.toNat idx)
  have size : off < 16 * count := by
    dsimp [off]
    unfold RangesRemove.listSize at high
    omega
  have inRows : idx < count := by dsimp [idx]; omega
  have inSlot : b < 16 := Nat.mod_lt _ (by decide)
  have selected := congrArg (fun xs : List Interval => xs[idx]?) same
  have value : (List.range count)[idx]? = some idx := by
    simp [inRows]
  simp only [List.getElem?_map, value, Option.map_some] at selected
  have lo := congrArg (fun r : Interval => r.start) (Option.some.inj selected)
  have hi := congrArg (fun r : Interval => r.stop) (Option.some.inj selected)
  have ptr : a = slot + BitVec.ofNat 64 b := by
    have addr : RangesRemove.slotAddress base.toNat idx + b = a.toNat := by
      dsimp [off, idx, b, RangesRemove.slotAddress]
      omega
    dsimp [slot]
    rw [← BitVec.ofNat_add, addr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [ptr]
  exact read64_block _ _ _ b inSlot lo hi

attribute [local irreducible] listBytes publicReadLimit

set_option maxHeartbeats 600000 in
/-- The caller's public key fixes precisely the bytes read by the leaf. -/
theorem public_entry_bytes (left right : Memory) (l : Layout)
    (validList : (listLoan (memoryBytes left) l).Valid)
    (validRequest : (requestLoan l).Valid)
    (key : PublicInputs (memoryBytes left) (memoryBytes right) l) :
    AgreesAt left right (PublicReadByte (memoryBytes left) l) := by
  intro a pub
  rcases pub with header | rows | request
  · subst a
    have h := key.2.1
    rw [count_machine _ _ l.list.isLt, count_machine _ _ l.list.isLt,
      BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    exact BitVec.eq_of_toNat_eq h
  · obtain ⟨low, high⟩ := rows
    let cap := (requestAt (memoryBytes left) l.request.toNat).capacity
    let count := RangesRemove.count (memoryBytes left) l.list.toNat
    have good : RangesRemove.supportedCapacity cap ∧ count ≤ cap := by
      apply Classical.byContradiction
      intro no
      have limit := publicReadLimit_invalid (memory := memoryBytes left) (l := l) no
      rw [limit] at high
      omega
    have limit := publicReadLimit_valid (memory := memoryBytes left) (l := l) good.1 good.2
    rw [limit] at high
    have fit : l.list.toNat + RangesRemove.listSize count ≤ 2^64 := by
      have room := publicReadLimit_bound (memoryBytes left) l
      rw [limit] at room
      change RangesRemove.listSize count ≤ listBytes (memoryBytes left) l at room
      have bound : l.list.toNat + listBytes (memoryBytes left) l ≤ 2^64 := validList
      omega
    exact active_public_bytes _ _ l.list count rfl key.2.1.symm fit (key.2.2 good.1 good.2) a low high
  · have within : l.request.toNat + 24 ≤ 2^64 := validRequest
    have req : requestAt (memoryBytes left) l.request.toNat =
        requestAt (memoryBytes right) l.request.toNat := key.1.symm
    have agree := request_public_bytes left right l within req
    exact agree a request

end Quic.RangesAdd.ARM64
