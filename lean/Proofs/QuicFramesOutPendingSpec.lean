import Proofs.QuicFramesOutPendingReads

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

private theorem ignored (s : Reference.AppPending.Stream) (h : s.id = Reference.AppPending.noSlot) :
    Reference.AppPending.piggyback s = false := by
  simp [Reference.AppPending.piggyback,h]

theorem pendingSlotSpec {xs : List Slot} (chain : Chain b w xs) (v : StreamOut.QueueView) :
    ((xs.map (pendingSlot b w)).map PublicSlot.reference).any Reference.AppPending.piggyback =
      ((xs.map (entry v)).map pendingStream).any Reference.AppPending.piggyback := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.any_cons,ih chain.2.2]
    have h := chain.2.1
    cases x with
    | unassigned i =>
      rw [ignored (pendingSlot b w (.unassigned i)).reference h,
        ignored (pendingStream (entry v (.unassigned i))) rfl]
    | assigned q f ls =>
      change AppFrames.Registered.Assigned (b.stream q.slot) w q f ls at h
      have tx := h.tx
      have lost := h.lost.count
      have sent := h.written
      have agree : (pendingSlot b w (.assigned q f ls)).reference =
          pendingStream (entry v (.assigned q f ls)) := by
        simp only [pendingSlot,Slot.index,PublicSlot.reference,entry,pendingStream,
          h.id,h.streamFlags,h.sent,← tx,← lost,← sent,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      rw [agree]

end Quic.FramesOut.Registered
