import Proofs.QuicRecordSentAccounting
import Proofs.QuicRecordSentArithmetic

namespace Quic.RecordSent.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

variable {p : Profile} {b : Buffers} {m orig : Bytes} {x : Input} {d : Nat}


open Quic.StreamFree.Registered (submem)


variable {r : Bytes}



theorem selected_eq (b : Buffers) (x : Input) :
    b.conn x + BitVec.ofNat 64 (Space.offset x.selected) = b.selected x := by
  rw [Buffers.conn,Buffers.selected,Input.base,BitVec.ofNat_add,BitVec.add_assoc]

theorem Agrees.spaceField (a : Agrees b orig x) (g : Geometry p b) (span : d+8 ≤ 496)
    (al : d % 8 = 0) : Field b (b.selected x + BitVec.ofNat 64 d) (x.base + d) := by
  have := a.valid.spaceRange
  apply g.field
  · rw [Buffers.selected,BitVec.add_assoc,BitVec.ofNat_add]
  · rw [a.extent]
    have := a.valid.separate
    have := a.valid.fits
    omega
  · omega

theorem outstandingRead (h : Valid x) :
    readLE x.accounted (x.base + 488) 8 = x.outstanding :=
  accountedPrior h (by have := h.spaceRange; omega)

theorem nowRead (h : Valid x) : readLE x.incremented 208 8 = x.now := by
  refine Eq.trans ?_ (accountedPrior h (i := 208) (by omega))
  apply StreamDropRx.readLE_agree
  intro j hj
  have := h.spaceRange
  exact if_neg (by dsimp; omega)

end Quic.RecordSent.Registered
