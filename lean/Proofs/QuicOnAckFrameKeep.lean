import Proofs.QuicOnAckBorrow

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes Heap)
open Quic.DetectLoss.Registered (Ring)
open Quic.RecordGone.Registered (FrameData)
open Quic.RefAcked (action lookup)

set_option maxHeartbeats 1400000
set_option maxRecDepth 32000

variable {m u : Bytes} {i : Nat} {ps freed : List Nat} {r : Ring} {b : Buffers}
  {f : RecordGone.FrameCall} {c : RecordGone.Registered.Buffers}

theorem selectedStream {q} (selected : action m f.reference = .stream q) :
    lookup m f.reference ≠ 0 ∧ q.stream = (lookup m f.reference).toNat := by
  simp only [action] at selected
  generalize lookup m f.reference = slot at selected ⊢
  split at selected
  · split at selected
    · cases selected
    next live =>
      split at selected
      · cases selected
      cases selected
      exact ⟨live,rfl⟩
  cases selected

theorem selectedReset {s} (selected : action m f.reference = .reset s) :
    lookup m f.reference ≠ 0 ∧ s = (lookup m f.reference).toNat := by
  simp only [action] at selected
  generalize lookup m f.reference = slot at selected ⊢
  split at selected
  · split at selected
    · cases selected
    next live =>
      split at selected
      · cases selected;exact ⟨live,rfl⟩
      cases selected
  cases selected

structure References (d : FrameData c m f) (r : Ring) : Prop where
  resident : RingLoan d.heap [] r
  separate : ∀ {ps q}, action m f.reference = .stream q →
    ∀ h : Heap m c.extent, StreamAdvance.Queue h q.stream ps → RingLoan d.heap ps r

theorem frameKeep (d : FrameData c m f) (rights : References d r)
    (conn : f.connection = b.conn) (fit : f.reference < 2^64) (ack : f.acknowledged = true)
    (h : Heap m c.extent) (queue : ∀ q, action m f.reference = .stream q →
      StreamAdvance.Queue h q.stream ps)
    (effect : RefAcked.Result c.extent f.reference m ps freed u)
    (hit : RecoveryByte b r i) : u i = m i := by
  unfold RefAcked.Result at effect
  cases act : action m f.reference with
  | ignore =>
    rw [act] at effect
    rw [effect.2]
  | reset s =>
    rw [act] at effect
    obtain ⟨live,addr⟩ := selectedReset act
    have away := (frameByte d conn fit live rights.resident hit).1
    rw [effect.2,addr]
    simp only [RefAcked.resetSlot,StreamAdvance.flagsField,HeapAlloc.Write.apply]
    rw [if_neg (by omega)]
  | stream q =>
    rw [act] at effect
    obtain ⟨live,addr⟩ := selectedStream act
    have owned := queue q act
    obtain ⟨away,held⟩ := frameByte d conn fit live (rights.separate act h owned) hit
    rw [← addr] at away
    exact (held.rebase h).acked away owned (d.valid ack q act) effect

theorem applyKeep (d : FrameData c m f) (rights : References d r)
    (conn : f.connection = b.conn) (fit : f.reference < 2^64) (ack : f.acknowledged = true)
    (step : RecordGone.Apply c.extent m f freed u)
    (hi : i < c.extent) (hit : RecoveryByte b r i) : u i = m i := by
  cases step with
  | loss kind => simp [ack] at kind
  | ack _ heap queue _ _ effect same =>
    exact (same i hi).trans (frameKeep d rights conn fit ack heap queue effect hit)

end Quic.OnAck.Registered
