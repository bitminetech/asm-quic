import Proofs.QuicRangesAddX86Bytes

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered

def AgreesAt (left right : Mem) (allowed : Word → Prop) : Prop :=
  ∀ a, allowed a → left.read a = right.read a

private theorem read64_agree_byte (left right : Mem) (base : Word)
    (equal : left.readSize .q base = right.readSize .q base) (i : Nat) (within : i < 8) :
    left.read (base + BitVec.ofNat 64 i) = right.read (base + BitVec.ofNat 64 i) := by
  rw [← extract_read_byte _ _ _ within, ← extract_read_byte _ _ _ within, equal]

private theorem read64_block (left right : Mem) (base : Word) (i : Nat) (within : i < 16)
    (lo : left.readSize .q base = right.readSize .q base)
    (hi : left.readSize .q (base + 8) = right.readSize .q (base + 8)) :
    left.read (base + BitVec.ofNat 64 i) = right.read (base + BitVec.ofNat 64 i) := by
  by_cases first : i < 8
  · exact read64_agree_byte _ _ _ lo i first
  · have ptr : base + BitVec.ofNat 64 i = (base+8) + BitVec.ofNat 64 (i-8) := by
      rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
        show 8 + (i - 8) = i by omega]
    rw [ptr]
    exact read64_agree_byte _ _ _ hi (i-8) (by omega)

private theorem request_public_bytes (left right : Mem) (l : Layout)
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

private theorem active_public_bytes (left right : Mem) (base : Word) (count : Nat)
    (leftCount : RangesRemove.count (memoryBytes left) base.toNat = count)
    (rightCount : RangesRemove.count (memoryBytes right) base.toNat = count)
    (fits : base.toNat + RangesRemove.listSize count ≤ 2^64)
    (same : active (memoryBytes left) base.toNat = active (memoryBytes right) base.toNat) :
    ∀ a : Word, base.toNat + 8 ≤ a.toNat →
      a.toNat < base.toNat + RangesRemove.listSize count → left.read a = right.read a := by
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

/-- Exactly the original bytes used by request validation, ordered slot reads,
hardware fetches and the return. -/
def PublicByte (mem : ByteMemory) (l : Layout) (a : Word) : Prop :=
  a = l.list ∨
  (let count := RangesRemove.count mem l.list.toNat
   let cap := (requestAt mem l.request.toNat).capacity
   RangesRemove.supportedCapacity cap ∧ count ≤ cap ∧
     l.list.toNat + 8 ≤ a.toNat ∧ a.toNat < l.list.toNat + RangesRemove.listSize count) ∨
  (requestLoan l).Contains a ∨
  (codeLoan l image).Contains a ∨
  l.stack.toNat ≤ a.toNat ∧ a.toNat < l.stack.toNat + 8

attribute [local irreducible] listBytes memoryBytes

set_option maxHeartbeats 650000 in
/-- Public inputs and the linked return edge fix every readable original byte. -/
theorem public_entry_bytes (left right : Mem) (l : Layout)
    (validList : (listLoan (memoryBytes left) l).Valid)
    (validRequest : (requestLoan l).Valid)
    (validCode : (codeLoan l image).Valid)
    (validStack : l.stack.toNat + 8 ≤ 2^64)
    (codeLeft : HasImage l.code left) (codeRight : HasImage l.code right)
    (retLeft : left.readSize .q l.stack = l.continuation)
    (retRight : right.readSize .q l.stack = l.continuation)
    (key : PublicInputs (memoryBytes left) (memoryBytes right) l) :
    AgreesAt left right (PublicByte (memoryBytes left) l) := by
  intro a pub
  rcases pub with header | rows | req | text | stack
  · subst a
    have h := key.2.1
    rw [count_machine _ _ l.list.isLt, count_machine _ _ l.list.isLt,
      BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    exact BitVec.eq_of_toNat_eq h
  · obtain ⟨supported, enough, low, high⟩ := rows
    let cap := (requestAt (memoryBytes left) l.request.toNat).capacity
    let count := RangesRemove.count (memoryBytes left) l.list.toNat
    have valid : l.list.toNat + RangesRemove.listSize cap ≤ 2^64 := by
      have loan : l.list.toNat + listBytes (memoryBytes left) l ≤ 2^64 := validList
      have size : listBytes (memoryBytes left) l = RangesRemove.listSize cap := by
        unfold listBytes
        exact if_pos supported
      rwa [size] at loan
    have extent : l.list.toNat + RangesRemove.listSize count ≤ 2^64 := by
      unfold RangesRemove.listSize at valid ⊢
      change count ≤ cap at enough
      omega
    exact active_public_bytes left right l.list count rfl key.2.1.symm extent (key.2.2 supported enough) a low high
  · exact request_public_bytes left right l validRequest key.1.symm a req
  · have inside : l.code.toNat ≤ a.toNat ∧ a.toNat < l.code.toNat + image.length := text
    let offset := a.toNat - l.code.toNat
    have fits : offset < image.length := by dsimp [offset]; omega
    have limit : l.code.toNat + image.length ≤ 2^64 := validCode
    have addr : a = address l.code offset := by
      apply BitVec.eq_of_toNat_eq
      unfold address
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
        Nat.mod_eq_of_lt (by omega : l.code.toNat + offset < 2^64)]
      dsimp [offset]
      omega
    rw [addr, codeLeft offset fits, codeRight offset fits]
  · let offset := a.toNat - l.stack.toNat
    have fits : offset < 8 := by dsimp [offset]; omega
    have addr : a = l.stack + BitVec.ofNat 64 offset := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
        Nat.mod_eq_of_lt (by omega : l.stack.toNat + offset < 2^64)]
      dsimp [offset]
      omega
    rw [addr]
    exact read64_agree_byte _ _ _ (retLeft.trans retRight.symm) offset fits


/-- Two live memories agree on every byte of this read. -/
theorem agree_read {left right : Mem} {allows : Val → Prop}
    (agree : AgreesAt left right allows) (width : Size) (base : Val)
    (covers : ∀ i < width.bytes, allows (base + BitVec.ofNat 64 i)) :
    left.readSize width base = right.readSize width base := by
  apply readSize_of_bytes
  intro i hi
  have bytes := agree _ (covers i hi)
  have within := (base + BitVec.ofNat 64 i).isLt
  unfold memoryBytes
  simp only [if_pos within, BitVec.ofNat_toNat, BitVec.setWidth_eq, bytes]

/-- Fetch and decode depend only on the linked code and the current instruction address. -/
theorem agree_fetch {left right : Cpu} {allows : Val → Prop}
    (agree : AgreesAt left.mem right.mem allows) (base : Val)
    (covers : ∀ i < image.length, allows (address base i)) (pc : left.rip = right.rip) :
    fetch base left = fetch base right := by
  have code : (List.range image.length).map (fun i => UInt8.ofBitVec (left.mem.read (address base i))) =
      (List.range image.length).map (fun i => UInt8.ofBitVec (right.mem.read (address base i))) := by
    apply List.map_congr_left
    intro i hi
    rw [agree _ (covers i (List.mem_range.mp hi))]
  unfold fetch
  rw [pc, code]

end Quic.RangesAdd.X86_64
