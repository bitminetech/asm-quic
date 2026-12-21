import Expected.QuicStreamTellRoomCall
import Expected.QuicStreamTellActionCall
import Expected.QuicStreamTellStreamCall
import Expected.QuicStreamTellConnCall
import Expected.QuicStreamTellPayload
import Expected.QuicStreamTellHeap
import Proofs.QuicStreamTellEffects
import Proofs.QuicStreamTellPublic

namespace Quic.StreamTell.Registered

abbrev ReceiveLog (α : Type) :=
  List (Observation (RoomLog ⊕ ActionLog ⊕ StreamLog ⊕ ConnHandleLog ⊕ CopyLog ⊕ HeapLog ⊕ α))

def allowance (xs : List Segment) := 100 + 2590*xs.length + 8*(xs.flatMap Segment.data).length

theorem allowanceCons (x : Segment) (xs : List Segment) :
    allowance (x::xs) = 2590+8*x.data.length+allowance xs := by
  simp only [allowance,List.length_cons,List.flatMap_cons,List.length_append]
  omega

theorem maskedLength (x : Segment) : x.mask.data.length = x.data.length := by simp [Segment.mask]

theorem maskSelected (q : Request) (s : State) (x : Segment) :
    selectedSize q.mask s.mask x.mask = selectedSize q s x := by
  rw [selectedSize,roomMask,maskedLength];rfl

theorem maskReceived (s : State) (x : Segment) (xs : List Segment) (n : Nat) :
    (received s x xs n).mask = received s.mask x.mask (xs.map Segment.mask) n := by
  unfold received
  dsimp only
  rw [← maskTake]
  rfl

theorem maskRemaining (s : State) (x : Segment) (xs : List Segment) (n : Nat) :
    (remaining s x xs n).mask = remaining s.mask x.mask (xs.map Segment.mask) n := by
  unfold remaining
  rw [← maskTake,← maskRetain]
  rfl

end Quic.StreamTell.Registered
