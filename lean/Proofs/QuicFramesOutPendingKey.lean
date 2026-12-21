import Proofs.QuicFramesOutPendingSpec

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



set_option maxHeartbeats 350000

theorem pendingConnSpec (b : Buffers) (word : Word) (byte : Byte) :
    (pendingConn b).reference = pendingConnection (request b word byte) (initial b byte) := by
  simp only [pendingConn,PublicConnection.reference,pendingConnection,initial,AppFrames.initial,
    AppFrames.State.retirement,request,apply_ite UInt64.toBitVec]
  rfl

theorem pendingAnswer (p : Profile) (r : Address) (m : Bytes) (h : Inputs b w) :
    (pendingKey p b r w).expected =
      if piggyback (readRequest b m) (initial b (byteView m)) then 1 else 0 := by
  let v := view b (wordAt m) (byteView m)
  have slot := pendingSlotSpec h.chain v
  unfold Public.expected piggyback
  change (if Reference.AppPending.pending (pendingConn b).reference
    ((b.slots.map (pendingSlot b w)).map PublicSlot.reference) 0 then 1 else 0) = _
  have conn : (pendingConn b).reference =
      pendingConnection (readRequest b m) (initial b (byteView m)) :=
    pendingConnSpec b (wordAt m) (byteView m)
  rw [conn]
  simp only [Reference.AppPending.pending,beq_self_eq_true,ite_true,slot]
  rfl

end Quic.FramesOut.Registered
