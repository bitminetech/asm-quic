import Proofs.QuicRecordGoneChildLink
import Proofs.QuicRecordGoneProtect

namespace Quic.RecordGone.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.RangesAdd (readWord)
variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {mem orig : Bytes} {f : FrameCall} {i : Nat}
set_option maxHeartbeats 1200000

theorem frame_small (a : Input orig p) (g : Geometry pr p)
    (atIndex : (frameCalls (stateBytes orig p) (request (requestBytes orig p)))[i]? = some f) :
    f.reference < 2^64 := by
  let r := request (requestBytes orig p)
  have bound : r.record+128 ≤ p.extent := a.valid.2.2.2.2.2.2.2.1.2
  have lt := (List.getElem?_eq_some_iff.mp atIndex).choose
  have step : i < 6 := Nat.lt_of_lt_of_le lt (frames_le a.valid)
  have lim : p.state.toNat + p.extent ≤ 2^64 := g.stateValid
  have pos : f.reference = r.record+24+16*i := (get_frame _ _ atIndex).2.2.1
  omega

def FrameData.reindex {m : Bytes} (data : FrameData p m f)
    (v : Address) (eq : v = BitVec.ofNat 64 f.reference) :
    { layout : RefStream.Layout p.state v (readWord m 928) (readWord m 936) //
      layout.stateSize = p.extent ∧ layout.heapOffset = data.heap.start ∧
      data.slot < layout.connectionCount } := by
  subst v
  exact ⟨data.layout,data.extent,data.boundary,data.index⟩

theorem first_ref {v : Nat} (word : RefLost.requestAt mem v = f.lost) :
    readWord mem v = BitVec.ofNat 64 f.reference := by
  have eq := congrArg RefLost.Request.ref word
  simp only [RefLost.requestAt,FrameCall.lost] at eq
  exact eq

def FrameData.admitAck (d : Children l)
    (data : FrameData p (RefAcked.Registered.stateBytes mem (ackBuffers p d)) f)
    (word : RefAcked.Registered.refOffset mem (ackBuffers p d) = BitVec.ofNat 64 f.reference)
    (fit : f.reference < 2^64) (mode : f.acknowledged = true) :
    RefAcked.Registered.Input mem (ackBuffers p d) := by
  obtain ⟨layout,sz,heapAt,idx⟩ := data.reindex (RefAcked.Registered.refOffset mem (ackBuffers p d)) word
  have eq : (RefAcked.Registered.refOffset mem (ackBuffers p d)).toNat = f.reference := by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  refine ⟨data.heap,layout,sz,heapAt,data.offsets,?_,?_⟩
  · rw [eq];exact data.queue mode
  · rw [eq];exact data.valid mode

def FrameData.admitLoss (d : Children l)
    (data : FrameData p (RefLost.Registered.stateBytes mem (lossBuffers p d)) f)
    (eq : RefLost.Registered.request mem (lossBuffers p d) = f.lost)
    (fit : f.connection < 2^64) (small : f.space < 3) (mode : f.acknowledged = false) :
    RefLost.Registered.Input mem (lossBuffers p d) := by
  have first : RefLost.Registered.refOffset mem (lossBuffers p d) = BitVec.ofNat 64 f.reference := by
    unfold RefLost.Registered.refOffset
    unfold RefLost.Registered.request at eq
    exact first_ref eq
  obtain ⟨layout,sz,heapAt,idx⟩ := data.reindex (RefLost.Registered.refOffset mem (lossBuffers p d)) first
  refine ⟨layout,sz,data.heap.sizeWord,data.slot,idx,?_,?_,?_⟩
  · rw [eq]
    change (BitVec.ofNat 64 f.connection).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,data.connection]
  · rw [eq]
    change (BitVec.ofNat 64 f.space).toNat < 3
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact small
  · rw [eq];exact data.losses mode

end Quic.RecordGone.Registered