import Expected.QuicStreamTellArena
import Proofs.QuicStreamTellAfterFacts
import Proofs.QuicStreamTellOpenMode
import Proofs.QuicStreamTellSchedule

namespace Quic.StreamTell.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)

variable {p : Profile} {b : Buffers} {m : Bytes} {q : Request} {s : State} {mode : OpenMode}

theorem openArena (g : Geometry p b) (data : ListReady b m s.count 40) (q : Request) :
    Matches b.extent (localBytes b (opened b m q s.count (flags s)))
      (put (localBytes b m) (b.layout.stream+48) (flags s &&& ~~~2)) :=
  Matches.putWord ((data.taggedFrame g q).localView g) (g.streamAddr (d := 48) (by decide)) _

theorem maskAfterOpen (q : Request) (s : State) :
    (afterOpen q s).mask = afterOpen q.mask s.mask := by
  rw [afterOpen,maskFlags,maskAppend];rfl

theorem openingConditions (h : OnEntry q s mode) (ok : Opening mode) :
    flags s &&& 2 ≠ 0 ∧ ¬ (q.id = -1 ∧ flags s &&& 1 = 0) := by
  rcases ok with rfl|rfl
  · exact ⟨h.1,fun pair => h.2 pair.1⟩
  · exact ⟨h.1,fun pair => h.2.2 pair.2⟩

theorem totalBudget (b : Buffers) (tx : List Nat) (xs : List Segment) :
    executionBudget b tx xs = 170 + (allowance xs + tailBudget b tx xs) := by
  unfold executionBudget allowance tailBudget destructorBudget
  omega

end Quic.StreamTell.Registered
