import Expected.QuicZeroContract

namespace Quic.Zero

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
  intro before after dst count extentValid zeroed
  have size : (reference count).2.size = count := by
    simp [reference, EthLib.Base.packBytes, ByteArray.size]
  refine ⟨rfl, size, ?_⟩
  intro i hi
  have ic : i < count := size ▸ hi
  have d := address_toNat dst i (by omega)
  have inside : Inside dst count (address dst i) := by
    unfold Inside
    omega
  rw [zeroed, if_pos inside]
  simp [reference, EthLib.Base.packBytes, ByteArray.instGetElemNatUInt8LtSize, ByteArray.get]

theorem zeroed_empty (memory : ByteMemory) (dst : Address) : Zeroed memory memory dst 0 := by
  intro p
  have empty : ¬ Inside dst 0 p := by exact fun ⟨hle,hlt⟩ => by omega
  rw [if_neg empty]

theorem extend {before now next : ByteMemory} {dst : Address} {done width count : Nat}
    (validDst : dst.toNat + count ≤ 2^64)
    (doneBytes : Zeroed before now dst done)
    (footprint : done + width ≤ count)
    (copied : ∀ j, j < width → next (address dst (done + j)) = 0)
    (frame : ∀ p, (∀ j, j < width → p ≠ address dst (done + j)) → next p = now p) :
    Zeroed before next dst (done + width) := by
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
        _ = 0 := copied j jWidth

  · rw [if_neg inside, frame p, doneBytes, if_neg]
    · exact fun earlier => inside ⟨earlier.1, by have := earlier.2; omega⟩
    · intro j hj equal
      have dest := address_toNat dst (done + j) (by omega)
      have pe := congrArg BitVec.toNat equal
      exact inside ⟨by omega, by omega⟩

end Quic.Zero
