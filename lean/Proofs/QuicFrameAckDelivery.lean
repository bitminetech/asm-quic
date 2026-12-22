import Expected.QuicFrameAckDelivery
import Proofs.QuicFrameAckRows
import Proofs.QuicOnAckBatch

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written subvalid submem subinside)

open OnAck.Registered (Batch SpaceID Ranges)

variable {p : Profile} {b : Buffers} {m t : Bytes} {xs ys : Slots}
    {a : OnAck.Registered.Buffers} {q : Request} {d : Batch}
    {loss : DetectLoss.Expected.Input} {size nextPN space used : Nat}

theorem recoveryArgs (layout : RecoveryLayout p b a)
    (bank : Words (b.locals p) t (ackWords p b q ++ xs)) :
    OnAck.Registered.Arguments a t (recoveryRequest q) := by
  have pos (i : Nat) : cell p b (ackAt p) + BitVec.ofNat 64 i =
      cell p b (ackAt p+i) := by rw [cell,cell,BitVec.ofNat_add,BitVec.add_assoc]
  constructor
  · rw [layout.request,layout.conn]
    exact bank.value (ackAt p) _ (by simp [ackWords])
  · rw [layout.request,show (8:Address) = BitVec.ofNat 64 8 from rfl,pos]
    exact bank.value (ackAt p+8) _ (by simp [ackWords,recoveryRequest])
  · rw [layout.request,show (16:Address) = BitVec.ofNat 64 16 from rfl,pos]
    exact bank.value (ackAt p+16) _ (by simp [ackWords,recoveryRequest])
  · rw [layout.request,show (24:Address) = BitVec.ofNat 64 24 from rfl,pos]
    exact bank.value (ackAt p+24) _ (by simp [ackWords,recoveryRequest])

theorem recoveryValid (layout : RecoveryLayout p b a)
    (delivery : Delivered size nextPN space used q)
    (state : RecoveryState p b a m q d loss)
    (h : Working p b m t (ackWords p b q ++ xs) (rows q.ranges.reverse ++ ys)) :
    d.Valid p a t loss := by
  have count : q.ranges.reverse.length = d.q.count.toNat := by
    have cap := delivery.capacity
    change q.ranges.length ≤ 763 at cap
    rw [state.request,List.length_reverse,recoveryRequest]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show q.ranges.length < 2^64 by omega)]
  have pairs : Ranges a d.q t 0 d.ranges := by
    have array := published layout.addr layout.size (rs := q.ranges.reverse)
      (fun r hr => delivery.valid r (List.mem_reverse.mp hr)) h.work (.nil count)
    rw [List.reverse_reverse,List.append_nil,← state.ranges] at array
    exact array
  obtain ⟨history,sent,later⟩ := state.storage t h.arena pairs
  exact ⟨state.request.symm ▸ recoveryArgs layout h.bank,
    fun _ => ⟨by rw [layout.size];decide,state.choose,state.space,pairs,history,sent,later⟩⟩

end Quic.FrameAck.Registered
