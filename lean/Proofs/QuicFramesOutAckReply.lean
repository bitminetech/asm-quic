import Proofs.QuicFramesOutAckResult
import Proofs.QuicFramesOutUpdate

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}


variable {r : Address} {w : Word} {f : AckFrame.Interval} {rs : List AckFrame.Interval}

def ackPayload (b : Buffers) :=
  match b.ranges with
  | [] => []
  | first::rest => match AckFrame.reference (ackJob b first rest) with
    | .ok data => data
    | .error _ => []

def ackAdvance (b : Buffers) :=
  if (ackPayload b).isEmpty then 0 else b.start + (ackPayload b).length

def ackValue (b : Buffers) := BitVec.ofNat 64 (ackAdvance b)
def beforeCommit (b : Buffers) (m : Bytes) :=
  extend (initial b (byteView m)) (ackPayload b)
def afterAck (b : Buffers) (m : Bytes) :=
  ack (readRequest b m) (initial b (byteView m))

theorem ackDataEq (send : wantsAck b = true) (m : Bytes) :
    ackBytes (readRequest b m) (initial b (byteView m)) = ackPayload b := by
  obtain ⟨first,rest,shape,due⟩ := sendAck b m send
  unfold ackBytes ackPayload
  rw [show (readRequest b m).ranges = b.ranges from rfl,shape]
  simp only [due,if_true]
  rfl

theorem ackZero (fit : b.start + (ackPayload b).length ≤ 1184) :
    ackValue b = 0 ↔ ackPayload b = [] := by
  unfold ackValue ackAdvance
  cases h : ackPayload b with
  | nil => simp
  | cons x xs =>
    rw [h,List.length_cons] at fit
    have val : (BitVec.ofNat 64 (b.start + (xs.length + 1))).toNat = b.start + (xs.length + 1) := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,List.length_cons,
      ← BitVec.toNat_inj,val,BitVec.toNat_zero]
    simp

theorem ackCursor (nonzero : ackValue b ≠ 0) :
    b.output + ackValue b = b.atByte (ackPayload b).length := by
  have no : (ackPayload b).isEmpty ≠ true := by
    intro h
    apply nonzero
    rw [ackValue,ackAdvance,if_pos h];rfl
  rw [ackValue,ackAdvance,if_neg no,byteAddr];rfl

theorem noAckCommit (send : wantsAck b = true) (m : Bytes) (empty : ackPayload b = []) :
    afterAck b m = beforeCommit b m := by
  rw [afterAck,ack,ackDataEq send,beforeCommit,empty]
  rfl

def resetAck (q : State) :=
  Update.keys.set (Update.deadline.set (Update.count.set q 0) 0xffffffffffffffff)
    (q.app.gate.spaceFlags &&& (~~~16))

theorem ackCommit (send : wantsAck b = true) (m : Bytes) (full : ackPayload b ≠ []) :
    afterAck b m = resetAck (beforeCommit b m) := by
  rw [afterAck,ack,ackDataEq send]
  have no : (ackPayload b).isEmpty ≠ true := by simpa using full
  simp only [no,if_false]
  rfl

structure AckReply (p : Profile) (b : Buffers) (orig t : Bytes)
    (slots : List (Nat × Address)) : Prop where
  value : wordAt t (scratchAt p b 24) = ackValue b
  fit : b.start + (ackPayload b).length ≤ 1184
  data : ∃ m, Installed p b m t slots ∧ DataView p b orig m (beforeCommit b orig)

theorem Installed.ackReply (bank : Installed p b m t (ackSlots p b slots)) (g : Geometry p b)
    (view : Views w m) (fields : Inputs b w) (free : ackFree p slots)
    (shape : b.ranges = f::rs)
    (result : AckFrame.Registered.outcome (ackBuffers p b r) t u (ackJob b f rs))
    (keep : ∀ v : Address, AckFrame.Registered.untouched p (ackBuffers p b r) v →
      u v.toNat = t v.toNat) : AckReply p b m u slots := by
  obtain ⟨wire,eq,packet,answer⟩ := result
  have data : ackPayload b = wire := by
    unfold ackPayload
    rw [shape]
    simp only [eq]
  subst wire
  obtain ⟨next,placed,frame⟩ := bank.afterAck g free packet keep
  refine ⟨?_,packet.1,next,frame,(DataView.initialState g fields view).append g packet.1 placed⟩
  exact congrArg (BitVec.ofNat 64) answer

end Quic.FramesOut.Registered
