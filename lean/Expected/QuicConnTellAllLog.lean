import Expected.QuicConnTellChain
import Expected.QuicConnTellRoomCall
import Expected.QuicConnTellActionCall
import Expected.QuicConnTellConnCall
import Expected.QuicConnTellPayload

namespace Quic.ConnTell.Registered

abbrev ChildLog := Sum RoomLog (Sum ActionLog (Sum ConnHandleLog (Sum CopyLog WalkEvent)))
abbrev Trace := List (Observation ChildLog)

def weight : ChildLog → Nat :=
  Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length walkWeight)))

def fromWalk (x : WalkEvent) : ChildLog := .inr (.inr (.inr (.inr x)))

end Quic.ConnTell.Registered
