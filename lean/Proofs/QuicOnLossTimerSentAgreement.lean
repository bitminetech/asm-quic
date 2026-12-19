import Proofs.QuicOnLossTimerSentRing
import Proofs.QuicOnLossTimerPost

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.SetLossTimer (Space spaceBase)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.CryptoUnacked (address frameOffset packedOffset readWord)

set_option maxHeartbeats 1000000

variable {pr : Profile} {p : Buffers} {q : Space} {m n : Bytes} {r : SentRing}
  {v : Address} {d w : Nat}


theorem SentInput.agreement (h : SentInput p m q r) (g : Geometry pr p)
    (view : View p n (posted p m q)) (byte : Address → BitVec 8)
    (same : ∀ x, byte x = (n x.toNat).toBitVec)
    (conn : wordAt n (p.work pr) = BitVec.ofNat 64 p.conn)
    (idx : wordAt n (p.work pr + 8) = q.id) :
    CryptoUnacked.Agreement (r.layout p pr q) (sentWord p m q) r.slots byte := by
  have small : Quic.Space.offset q.layout ≤ 1336 := by cases q <;> decide
  have field (d : Nat) (before : 1344 ≤ d) (after : d+8 ≤ 2520) :
      readWord byte (address p.connection d) = atWord m (address p.connection d) := by
    have fit : inside p.arena (address p.connection d) 8 := g.connWord after
    rw [readWord_view byte n same (subvalid g.state fit)]
    apply view.postWord g fit
    rw [g.space_nat,g.at_conn after]
    omega
  have slotByte {j : Nat} (hj : j < r.count) (d : Nat) (hd : d < 128) :
      byte (address (r.slot p j) d) = (m (address (r.slot p j) d).toNat).toBitVec := by
    obtain ⟨fit,away⟩ := h.slot_region g hj (d := d) (w := 1) hd (by decide)
    have loc := view (address (r.slot p j) d) (.inr (submem fit (by simp [Region.Contains])))
    have far : (spaceBase p.connection q).toNat+8 ≤ (address (r.slot p j) d).toNat := by
      rw [g.space_nat]
      omega
    rw [same,loc]
    simp only [posted,storeWord,Write.apply,if_neg (show ¬ (_ ∧ _ < _) from
      fun z => (Nat.not_lt_of_le far) z.2)]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (readWord_view byte n same (subvalid g.stack g.work.read)).trans conn
  · have convert : q.id = (spaceByte q).toBitVec.setWidth 64 := by cases q <;> rfl
    exact (readWord_view byte n same (subvalid g.stack g.workNext.read)).trans (idx.trans convert)
  · have loc : (r.layout p pr q).sent = cursor p q := by
      unfold CryptoUnacked.Layout.sent CryptoUnacked.address cursor spaceBase
      rw [BitVec.add_assoc,show (384 : Address) = BitVec.ofNat 64 384 by rfl,← BitVec.ofNat_add]
      cases q <;> rfl
    rw [loc,readWord_view byte n same (subvalid g.state (g.cursor q)),
      view.postWord g (g.cursor q) (by rw [g.space_nat,g.cursor_nat]; omega)]
    simp [sentWord,UInt64.toBitVec_ofNat]
  · exact (field 2216 (by decide) (by decide)).trans h.countWord
  · exact fun pos => (field 2192 (by decide) (by decide)).trans (h.offsetWord pos)
  · exact fun pos => (field 2200 (by decide) (by decide)).trans (h.capacityWord pos)
  · exact fun pos => (field 2208 (by decide) (by decide)).trans (h.headWord pos)
  · intro j hj
    exact (congrArg (fun x : BitVec 8 => x.getLsbD 0)
      (slotByte hj 19 (by decide))).trans (h.live j hj)
  · intro j hj live
    exact (slotByte hj 18 (by decide)).trans (congrArg UInt8.toBitVec (h.space j hj live))
  · intro j hj live space
    exact (slotByte hj 20 (by decide)).trans
      (congrArg UInt8.toBitVec (h.frames j hj live space).2)
  · intro j hj live space i hi
    have bound := (h.frames j hj live space).1
    change i < (r.record j).frames.length at hi
    exact (slotByte hj (frameOffset i) (by unfold frameOffset; omega)).trans
      (congrArg UInt8.toBitVec (h.kind j hj live space i hi))
  · intro j hj live space i hi kind
    have bound := (h.frames j hj live space).1
    change i < (r.record j).frames.length at hi
    obtain ⟨fit,after⟩ := h.slot_region g hj (d := packedOffset i) (w := 8)
      (by unfold packedOffset; omega) (by decide)
    have away : (spaceBase p.connection q).toNat + 8 ≤
        (address (r.slot p j) (packedOffset i)).toNat := by
      rw [g.space_nat]
      omega
    exact (readWord_view byte n same (subvalid g.state fit)).trans
      ((view.postWord g fit away).trans (h.packed j hj live space i hi kind))

end Quic.OnLossTimer.Registered
