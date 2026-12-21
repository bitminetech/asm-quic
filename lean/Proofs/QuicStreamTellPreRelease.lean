import Proofs.QuicStreamTellPublic
import Expected.QuicStreamTellFinishChanges
import Proofs.QuicStreamTellPeerReady

namespace Quic.StreamTell.Registered
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers}

def finishBytes (b : Buffers) (m : Bytes) (q : Request) (s : State) :=
  let u := afterCredit q s
  let t := creditBytes b m u.credit
  if willRelease q s && decide (flags u &&& 1 = 0) then peerBytes b t q u else t

theorem finishEffect (g : Geometry p b) (m : Bytes) (q : Request) (s : State) :
    Matches b.extent (localBytes b (finishBytes b m q s)) (finishArena b.layout q s (localBytes b m)) := by
  let u := afterCredit q s
  have first : Matches b.extent (localBytes b m) (localBytes b m) := fun _ _ => rfl
  have a := first.putWord (g.streamAddr (d := 336) (by decide)) u.credit.stream.advertised
  have c := a.putWord (g.streamAddr (d := 48) (by decide)) u.credit.stream.flags
  have d := c.putWord (g.connAddr (d := 2128) (by decide)) u.credit.connection.advertised
  have e := d.putWord (g.connAddr (d := 72) (by decide)) u.credit.connection.flags
  simp only [finishBytes,finishArena]
  split
  · have f := e.putWord (g.connAddr (d := 2176) (by decide)) (BitVec.ofNat 64 (u.peerDone+1))
    unfold peerBytes peerLimit
    split
    · exact (f.putWord (g.connAddr (d := 2168) (by decide)) (BitVec.ofNat 64 (peerLimit q u))).putWord
        (g.connAddr (d := 72) (by decide)) (u.credit.connection.flags ||| 256)
    · exact f
  · exact e

theorem finishResult (q : Request) (s : State) : finish q s =
    if willRelease q s then {beforeRelease q s with freed := true} else beforeRelease q s := by
  simp only [finish,beforeRelease,willRelease,afterCredit,Bool.and_eq_true,decide_eq_true_eq]
  split <;> rename_i h <;> simp only [h,Bool.false_eq_true,true_and,false_and,if_true,if_false]

theorem maskBefore (q : Request) (s : State) :
    (beforeRelease q s).mask = beforeRelease q.mask s.mask := by
  have key : afterCredit q.mask s.mask = (afterCredit q s).mask := rfl
  simp only [beforeRelease,key,show willRelease q.mask s.mask = willRelease q s from rfl,flagsMask]
  split
  · exact maskReplenish _ _
  · rfl

end Quic.StreamTell.Registered
