import Proofs.QuicFrameAckSegment

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Vget (relativeAddress)

variable {b : Buffers} {cur last : Address} {m : Bytes} {wire tail : Wire}
    {n v : Nat}

theorem Segment.drop (seg : Segment b m cur last wire) (n : Nat) (le : n ≤ wire.length) :
    Segment b m (cur + BitVec.ofNat 64 n) last (wire.drop n) := by
  have size := seg.size
  have lo := seg.lower
  have pos : (cur + BitVec.ofNat 64 n).toNat = cur.toNat + n :=
    Copy.address_toNat _ _ (by omega)
  refine ⟨by omega,seg.upper,by rw [List.length_drop];omega,?_⟩
  intro j hj
  rw [List.getElem_drop,← seg.data]
  simp only [relativeAddress,BitVec.ofNat_add,BitVec.add_assoc]

theorem Segment.advance (seg : Segment b m cur last wire) (pos : 0 < n) (le : n ≤ wire.length)
    (eq : tail = wire.drop n) :
    cur + BitVec.ofNat 64 n ≠ 0 ∧ Segment b m (cur + BitVec.ofNat 64 n) last tail := by
  have size := seg.size
  have addr : (cur + BitVec.ofNat 64 n).toNat = cur.toNat + n := Copy.address_toNat _ _ (by omega)
  refine ⟨?_,eq.symm ▸ seg.drop n le⟩
  intro h
  rw [h] at addr
  change 0 = _ at addr
  omega

theorem Segment.single (seg : Segment b m cur last wire) (parsed : decode wire = some (v,tail)) :
    cur + BitVec.ofNat 64 (wire.length-tail.length) ≠ 0 ∧
      Segment b m (cur + BitVec.ofNat 64 (wire.length-tail.length)) last tail := by
  have f := decode_field parsed
  exact seg.advance f.positive (Nat.sub_le _ _) f.suffix

end Quic.FrameAck.Registered
