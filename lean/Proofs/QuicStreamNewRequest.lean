import Proofs.QuicStreamNewBaseline
import Proofs.QuicStreamNewBorrow

namespace Quic.StreamNew.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (submem subvalid subinside)

open Quic.StreamFree.Registered (wordAt written Spill wordWritten wordPreserved)

variable {prof : Profile} {p : Buffers} {v base : Address} {mem orig m : Bytes}
    {values : List Address} {lo hi i left right : Nat}


open Quic.HeapAlloc.Registered (offset_nat)

theorem Geometry.requestInside (g : Geometry prof p) {d : Nat} (fit : d + 8 ≤ 24) :
    inside p.offsetRegion (p.offset + BitVec.ofNat 64 d) 8 := by
  have a : (p.offset + BitVec.ofNat 64 d).toNat = p.offset.toNat + d :=
    offset_nat g.offsetValid (d := d) (w := 8) fit (by decide)
  unfold inside Buffers.offsetRegion
  simp only [a]
  omega

theorem Geometry.requestWord (g : Geometry prof p) {d : Nat} (fit : d + 8 ≤ 24)
    (stable : ∀ v, untouched prof p v → mem v.toNat = orig v.toNat) :
    wordAt mem (p.offset + BitVec.ofNat 64 d) =
      BitVec.ofNat 64 (readLE (requestBytes orig p) d 8) := by
  have a : (p.offset + BitVec.ofNat 64 d).toNat = p.offset.toNat + d :=
    offset_nat g.offsetValid (d := d) (w := 8) fit (by decide)
  rw [wordAt,a]
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  obtain ⟨v,hv,ok⟩ := g.offset_safe (d+i) (by omega)
  rw [Nat.add_assoc,requestBytes,← hv]
  exact stable v ok

theorem Resources.connectionWord (r : Resources mem p) :
    readLE (requestBytes mem p) 0 8 = r.layout.base.conn := by
  have h := r.input.connection
  simp only [StreamNew.decode] at h
  exact h

end Quic.StreamNew.Registered
