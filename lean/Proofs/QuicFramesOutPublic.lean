import Proofs.QuicFramesOutOffsets
import Proofs.QuicAppFramesPublic

namespace Quic.FramesOut
open Registered (Buffers Byte Word request initial packetAt view)
open Quic.AppFrames.Registered (Slot entry)

/-- The unprotected bytes, including the challenge, are absent from the
    scheduling comparison. The packet recovery record is public. -/
structure Same (s t : State) : Prop where
  app : AppFrames.Same s.app t.app
  count : s.ackCount = t.ackCount
  deadline : s.ackAt = t.ackAt
  sent : s.sent = t.sent

variable {b : Buffers} {s t : State} {m m' : Byte} {w w' : Word}

theorem sameInitial (packet : ∀ i < 160, packetAt b m i = packetAt b m' i) :
    Same (initial b m) (initial b m') :=
  ⟨⟨rfl,rfl,rfl,rfl,packet,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem pendingViews (xs : List Slot) (a d : StreamOut.QueueView) :
    (xs.map (entry a)).map pendingStream = (xs.map (entry d)).map pendingStream := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,ih]
    cases x <;> rfl

theorem Same.room (h : Same s t) (b : Buffers) (w w' : Word) (m m' : Byte) :
    s.room (request b w m) = t.room (request b w' m') := by
  simp only [State.room,h.app.length]
  rfl

theorem Same.piggyback (h : Same s t) (b : Buffers) (w w' : Word) (m m' : Byte) :
    FramesOut.piggyback (request b w m) s = FramesOut.piggyback (request b w' m') t := by
  have c : pendingConnection (request b w m) s = pendingConnection (request b w' m') t := by
    simp only [pendingConnection,AppFrames.State.retirement,h.app.flags,h.app.pending,h.app.conn]
    rfl
  unfold FramesOut.piggyback
  rw [c]
  exact congrArg (fun xs => Reference.AppPending.pending (pendingConnection (request b w' m') t) xs 0)
    (pendingViews b.slots (view b w m) (view b w' m'))

theorem Same.ackBytes (h : Same s t) (b : Buffers) (w w' : Word) (m m' : Byte) :
    FramesOut.ackBytes (request b w m) s = FramesOut.ackBytes (request b w' m') t := by
  have due : ackDue (request b w m) s = ackDue (request b w' m') t := by
    simp only [ackDue,h.app.gate,h.count,h.deadline,h.piggyback b w w' m m']
    rfl
  unfold FramesOut.ackBytes
  simp only [due,show (request b w m).ranges = b.ranges from rfl,
    show (request b w' m').ranges = b.ranges from rfl]
  cases b.ranges <;> rfl

theorem Same.ack (h : Same s t) (b : Buffers) (w w' : Word) (m m' : Byte) :
    Same (FramesOut.ack (request b w m) s) (FramesOut.ack (request b w' m') t) := by
  simp only [FramesOut.ack,h.ackBytes b w w' m m']
  split
  · exact h
  · exact ⟨⟨h.app.flags,h.app.pending,h.app.conn,by simp only [h.app.gate],
       h.app.packet,rfl,h.app.changed⟩,rfl,rfl,h.sent⟩

theorem Same.closing (h : Same s t) (b : Buffers) (w w' : Word) (m m' : Byte) :
    Same (FramesOut.closing (request b w m) s) (FramesOut.closing (request b w' m') t) := by
  simp only [FramesOut.closing,h.app.flags,h.room b w w' m m']
  split
  · exact ⟨⟨rfl,h.app.pending,h.app.conn,h.app.gate,h.app.packet,rfl,h.app.changed⟩,
      h.count,h.deadline,h.sent⟩
  · exact h

theorem Same.amount (h : Same s t) (b : Buffers) (w w' : Word) (m m' : Byte) :
    FramesOut.amount (request b w m) s = FramesOut.amount (request b w' m') t := by
  simp only [FramesOut.amount,h.sent,h.room b w w' m m']
  simp [request,StreamRead.snapshot]

end Quic.FramesOut
