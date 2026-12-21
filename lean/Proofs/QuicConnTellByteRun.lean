import Proofs.QuicConnTellNoticeState
import Proofs.QuicStreamTellByteRun
import Proofs.QuicConnTell

namespace Quic.ConnTell.Registered
open Quic.StreamTell (Notice)
open Quic.StreamTell.Registered (byteRun leByte writtenBytes)
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (written wordAt subvalid submem)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.Action.Registered (address)

variable {b : Buffers} {p : Profile} {m t : Bytes} {count n base : Nat}
    {v w kind : Address} {xs ys : List UInt8}

theorem postedNat (_g : Geometry p b) {i : Nat} (hi : i < b.capacity) :
    posted b m kind count n (b.actions.toNat+i) =
      UInt8.ofBitVec (Action.stateByte (fun j => (m (b.actions.toNat+j)).toBitVec)
        (some (actionCommit kind count n)) i) := by
  unfold posted
  rw [if_pos (by omega),Nat.add_sub_cancel_left]

theorem ListReady.position (data : ListReady b m count n) (g : Geometry p b) :
    (actionRecord b count).toNat = b.actions.toNat + (24+count) :=
  offset_nat g.list data.enough (by have := data.width;omega)

theorem ListReady.header (data : ListReady b m count n) (g : Geometry p b) (kind : Address) :
    byteRun (posted b m kind count n) (actionRecord b count).toNat
      (Notice.le (BitVec.ofNat 64 n) ++ Notice.le kind) := by
  have cap := data.enough
  have wide := data.width
  have sz := g.size
  rw [data.position g]
  apply byteRun.append
  · intro i hi
    have h : i < 8 := by simpa using hi
    rw [leByte _ _ h,Nat.add_assoc,postedNat g (by omega)]
    simp only [Action.stateByte,actionCommit,Action.actionByte,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show n < 2^64 by omega)]
    rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,if_pos h]
  · intro i hi
    have h : i < 8 := by simpa using hi
    rw [leByte _ _ h,Notice.le_length,Nat.add_assoc,Nat.add_assoc,postedNat g (by omega)]
    simp only [Action.stateByte,actionCommit,Action.actionByte,Action.actionHeader]
    rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,if_neg (by omega),
      if_pos (by omega),Nat.add_sub_cancel_left]

end Quic.ConnTell.Registered
