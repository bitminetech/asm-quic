import Expected.QuicCopyContract

namespace Quic.Copy

theorem address_toNat (base : Address) (index : Nat)
    (fit : base.toNat + index < 2^64) : (address base index).toNat = base.toNat + index := by
  simp [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod,
    Nat.mod_eq_of_lt fit]

theorem address_index (base p : Address) (order : base.toNat ≤ p.toNat) :
    address base (p.toNat - base.toNat) = p := by
  apply BitVec.eq_of_toNat_eq
  have total : base.toNat + (p.toNat - base.toNat) = p.toNat := by omega
  have fit : base.toNat + (p.toNat - base.toNat) < 2^64 := by rw [total]; exact p.isLt
  rw [address_toNat _ _ fit, total]

theorem referenceBytes : ReferenceExpected := by
  intro before after dst src extent count room extentValid copied
  have size : (reference before src extent count room).2.size = count := by
    simp [reference, EthLib.Base.packBytes, ByteArray.size]
  refine ⟨rfl, size, ?_⟩
  intro i hi
  have ic : i < count := size ▸ hi
  have d := address_toNat dst i (by omega)
  have inside : Inside dst count (address dst i) := by
    unfold Inside
    omega
  rw [copied, if_pos inside]
  rw [show (address dst i).toNat - dst.toNat = i by omega]
  simp [reference, EthLib.Base.packBytes, EthLib.Base.readBytes, snapshot,
    ByteArray.instGetElemNatUInt8LtSize, ByteArray.get]


theorem copied_zero (memory : ByteMemory) (dst src : Address) : Copied memory memory dst src 0 := by
  intro p
  have empty : ¬ Inside dst 0 p := by exact fun ⟨hle,hlt⟩ => by omega
  rw [if_neg empty]

theorem futureSource {before now : ByteMemory} {dst src : Address} {done count offset : Nat}
    (valid : src.toNat + count ≤ 2^64)
    (safe : ForwardSafe dst src count)
    (doneBytes : Copied before now dst src done) (future : done ≤ offset) (within : offset < count) :
    now (address src offset) = before (address src offset) := by
  have srcNat := address_toNat src offset (by omega)
  have srcInside : Inside src count (address src offset) := by
    unfold Inside
    omega
  rw [doneBytes, if_neg]
  intro dstInside
  unfold Inside at dstInside
  rcases safe with below | disjoint
  · omega
  · exact disjoint _ ⟨dstInside.1, by omega⟩ srcInside

theorem extend {before now next : ByteMemory} {dst src : Address} {done width count : Nat}
    (validDst : dst.toNat + count ≤ 2^64)
    (validSrc : src.toNat + count ≤ 2^64)
    (safe : ForwardSafe dst src count)
    (doneBytes : Copied before now dst src done)
    (footprint : done + width ≤ count)
    (copied : ∀ j, j < width → next (address dst (done + j)) = now (address src (done + j)))
    (frame : ∀ p, (∀ j, j < width → p ≠ address dst (done + j)) → next p = now p) :
    Copied before next dst src (done + width) := by
  intro p
  by_cases inside : Inside dst (done + width) p
  · rw [if_pos inside]
    by_cases earlier : Inside dst done p
    · rw [frame p, doneBytes, if_pos earlier]
      intro j hj equal
      have d := address_toNat dst (done + j) (by omega)
      have pe := congrArg BitVec.toNat equal
      unfold Inside at earlier
      omega
    · have relative := address_index dst p inside.1
      have lower : done ≤ p.toNat - dst.toNat := by
        unfold Inside at inside earlier
        omega
      let j := p.toNat - dst.toNat - done
      have jWidth : j < width := by unfold Inside at inside; dsimp [j]; omega
      have index : done + j = p.toNat - dst.toNat := by dsimp [j]; omega
      calc
        next p = next (address dst (done + j)) := by rw [index, relative]
        _ = now (address src (done + j)) := copied j jWidth
        _ = before (address src (done + j)) := futureSource validSrc safe doneBytes (by omega) (by omega)
        _ = _ := by rw [index]
  · rw [if_neg inside, frame p, doneBytes, if_neg]
    · exact fun earlier => inside ⟨earlier.1, by have := earlier.2; omega⟩
    · intro j hj equal
      have dest := address_toNat dst (done + j) (by omega)
      have pe := congrArg BitVec.toNat equal
      exact inside ⟨by omega, by omega⟩

end Quic.Copy
