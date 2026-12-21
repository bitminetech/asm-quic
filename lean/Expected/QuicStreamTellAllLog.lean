import Expected.QuicStreamTellRoomCall
import Expected.QuicStreamTellActionCall
import Expected.QuicStreamTellStreamCall
import Expected.QuicStreamTellConnCall
import Expected.QuicStreamTellPayload
import Expected.QuicStreamTellHeap
import Expected.QuicStreamTellCredit
import Expected.QuicStreamTellRelease

namespace Quic.StreamTell.Registered

def noChild (S : Type) : Children S where
  Log := Empty
  run _ _ _ := False
  witness _ _ _ _ := False

abbrev TailEvent := CreditLog ⊕ ReleaseLog ⊕ Empty
abbrev ChildEvent := RoomLog ⊕ ActionLog ⊕ StreamLog ⊕ ConnHandleLog ⊕ CopyLog ⊕ HeapLog ⊕ TailEvent
abbrev Trace := List (Observation ChildEvent)

def tailWeight : TailEvent → Nat := Sum.elim List.length (Sum.elim List.length Empty.elim)
def weight : ChildEvent → Nat := (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length tailWeight))))))

def embedTail (log : TailEvent) : ChildEvent :=
  .inr (.inr (.inr (.inr (.inr (.inr log)))))

end Quic.StreamTell.Registered
