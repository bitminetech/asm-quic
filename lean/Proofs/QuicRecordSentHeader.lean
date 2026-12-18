import Proofs.QuicRecordSentRecordGeometry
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

theorem Agrees.slotField (a : Agrees b orig x) (g : Geometry p b) (span : d+8 ≤ 128)
    (al : d % 8 = 0) : Field b (b.slot x + BitVec.ofNat 64 d) (x.record + d) := by
  apply g.field
  · rw [Buffers.slot,BitVec.add_assoc,BitVec.ofNat_add]
  · rw [a.extent]
    have := a.valid.recordRange
    omega
  · have := a.valid.recordAligned
    omega

theorem Agrees.firstField (a : Agrees b orig x) (g : Geometry p b) :
    Field b (b.slot x) x.record := by
  apply g.field rfl _ a.valid.recordAligned
  rw [a.extent]
  have := a.valid.recordRange
  omega

theorem Agrees.clockField (a : Agrees b orig x) (g : Geometry p b) :
    Field b (b.state + 208) 208 := by
  apply g.field (d := 208) rfl _ (by decide)
  change 208 + 8 ≤ b.extent
  rw [a.extent]
  have := a.valid.fits
  have := a.valid.separate
  omega

theorem Agrees.requestRead (a : Agrees b orig x) (g : Geometry p b)
    (h : View b m (placed b orig r)) (span : d + 8 ≤ 144) (al : d % 8 = 0) :
    wordAt m (b.request + BitVec.ofNat 64 d) = BitVec.ofNat 64 (readLE x.request d 8) :=
  (g.requestWord span al).read g a
    (fun v hit => (h v (.inl hit)).trans (placed_input g hit))

theorem clockNumbered (h : Valid x) :
    readLE x.numbered 208 8 = x.now := by
  apply StreamDropRx.readLE_agree
  intro i hi
  have := h.recordRange
  have := h.separate
  unfold Input.numbered Input.reserve Write.apply
  dsimp only
  rw [if_neg (by omega),if_neg (by omega)]

theorem reservedSmall (h : Valid x) : x.used+1 < 2^64 := by
  have := h.capacity
  have := h.reserved
  omega

theorem reserveWord (x : Input) :
    (lookupInput x).index + 1 = BitVec.ofNat 64 (x.used+1) := by
  rw [BitVec.ofNat_add]
  rfl

theorem refWord (x : Input) :
    BitVec.ofNat 64 x.count <<< 4 = BitVec.ofNat 64 x.refBytes := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,Input.refBytes,BitVec.ofNat_mul]
  rfl

theorem packedWord (x : Input) :
    BitVec.ofNat 64 x.size + ((BitVec.ofNat 64 x.space +
      ((BitVec.ofNat 64 x.flags + 1 + (BitVec.ofNat 64 x.count <<< 8)) <<< 8)) <<< 16) =
      BitVec.ofNat 64 x.info := by
  have info : x.info = x.size + (x.space + (x.flags + 1 + x.count * 256) * 256) * 65536 := by
    unfold Input.info
    omega
  simp only [info,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.shiftLeft_eq_mul_twoPow]
  rfl

theorem packedWordRev (x : Input) :
    (((((BitVec.ofNat 64 x.count <<< 8) + BitVec.ofNat 64 x.flags + 1) <<< 8) +
      BitVec.ofNat 64 x.space) <<< 16) + BitVec.ofNat 64 x.size = BitVec.ofNat 64 x.info := by
  rw [← packedWord,BitVec.add_comm _ (BitVec.ofNat 64 x.size),
    BitVec.add_comm _ (BitVec.ofNat 64 x.space),BitVec.add_assoc
      (BitVec.ofNat 64 x.count <<< 8), BitVec.add_comm (BitVec.ofNat 64 x.count <<< 8)]
  rfl

end Quic.RecordSent.Registered
