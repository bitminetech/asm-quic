import Expected.QuicStreamTellClosing
import Expected.QuicStreamTellAllLog
import Proofs.QuicStreamTellPreRelease
import Proofs.QuicStreamTellReleaseFacts
import Proofs.QuicStreamTellLift

namespace Quic.StreamTell.Registered
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

theorem queueBefore (q : Request) (s : State) :
    (beforeRelease q s).queue = s.queue := by
  simp only [beforeRelease,replenish,afterCredit];split <;> first | rfl | split <;> rfl

theorem liveBefore (q : Request) (s : State) :
    (beforeRelease q s).freed = s.freed := by
  simp only [beforeRelease,replenish,afterCredit];split <;> first | rfl | split <;> rfl

theorem maskReleaseKey (p : Profile) (b : Buffers) (calls : Calls p) (deps : Dependencies p)
    (tx : List Nat) (xs : List Segment) (top : StreamFree.Shape) :
    releaseKey p b calls deps tx (xs.map Segment.mask) top =
      releaseKey p b calls deps tx xs top := by
  unfold releaseKey
  rw [List.map_map]
  rfl

theorem stepNotNested {α : Type} {xs : List Event} {k : Callee} {log : α} :
    Observation.nested k log ∉ xs.map Observation.step := by simp

end Quic.StreamTell.Registered
