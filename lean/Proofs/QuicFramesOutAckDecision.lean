import Proofs.QuicFramesOutPendingTrace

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

open Quic.Expected.AppPending.Baseline (Public PublicSlot PublicConnection Arguments publicInputs)
open Quic.Expected.AppPending (read64 slotAddress)
open Quic.AppFrames.Registered (head entry)
variable {w : Word} {r : Address}



def queryFlag (b : Buffers) :=
  Reference.AppPending.pending (pendingConn b).reference
    ((b.slots.map (entry (view b (fun _ => 0) (fun _ => 0)))).map pendingStream) 0

def wantsAck (b : Buffers) := (ackPlan b).due (queryFlag b)

theorem queryFlagEq (b : Buffers) (m : Bytes) :
    queryFlag b = piggyback (readRequest b m) (initial b (byteView m)) := by
  unfold queryFlag piggyback readRequest
  rw [pendingConnSpec b (wordAt m) (byteView m),
    pendingViews b.slots _ (view b (wordAt m) (byteView m))]
  rfl

theorem queryZero (b : Buffers) (m : Bytes) :
    pendingValue b m = 0 ↔ queryFlag b = false := by
  rw [pendingValue,← queryFlagEq]
  cases queryFlag b <;> decide

theorem wantsAckEq (b : Buffers) (m : Bytes) :
    wantsAck b = (b.ranges.length != 0 &&
      ackDue (readRequest b m) (initial b (byteView m))) := by
  rw [wantsAck,ackPlan,queryFlagEq b m,← scheduleDue]
  split
  next empty => rw [empty];rfl
  next nonempty => rw [show (b.ranges.length != 0) = true from bne_iff_ne.mpr nonempty,Bool.true_and]

theorem skipAck (b : Buffers) (m : Bytes) (skip : wantsAck b = false) :
    ack (readRequest b m) (initial b (byteView m)) = initial b (byteView m) := by
  rw [wantsAckEq b m] at skip
  have empty : ackBytes (readRequest b m) (initial b (byteView m)) = [] := by
    unfold ackBytes
    rw [show (readRequest b m).ranges = b.ranges from rfl]
    cases h : b.ranges with
    | nil => rfl
    | cons x xs =>
      rw [show (b.ranges.length != 0) = true by simp [h],Bool.true_and] at skip
      simp [skip]
  rw [ack,empty]
  rfl

theorem sendAck (b : Buffers) (m : Bytes) (send : wantsAck b = true) :
    ∃ first rest, b.ranges = first::rest ∧
      ackDue (readRequest b m) (initial b (byteView m)) = true := by
  rw [wantsAckEq b m,Bool.and_eq_true] at send
  cases h : b.ranges with
  | nil => simp [h] at send
  | cons x xs => exact ⟨x,xs,rfl,send.2⟩

end Quic.FramesOut.Registered
