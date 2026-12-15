import Reference.QuicRangesAdd

namespace Quic.StreamLost
open EthLib.Base.ByteOrder
open Quic.RangesAdd (ByteMemory readWord)

/-- Stream-relative offsets and the FIN indication from a lost STREAM frame or
    an exact interval omitted from the bounded acknowledgement list. -/
structure Request where
  first : BitVec 64
  stop : BitVec 64
  fin : BitVec 64
  deriving DecidableEq, Repr

def requestAt (m : ByteMemory) (p : Nat) : Request :=
  ⟨readWord m p,readWord m (p+8),readWord m (p+16)⟩

structure State where
  flags : BitVec 64
  acknowledged : BitVec 64
  acks : BitVec 64
  deriving DecidableEq, Repr

def stateAt (m : ByteMemory) (b : Nat) : State :=
  ⟨readWord m (b+48),readWord m (b+112),readWord m (b+200)⟩

def State.reset (s : State) := s.flags.getLsbD 11

/-- A reset stream or a FIN that has already been acknowledged needs no FIN retry. -/
def retryFin (s : State) (q : Request) :=
  !s.reset && q.fin != 0 && !s.acks.getLsbD 63

def lostRange (s : State) (q : Request) : RangesAdd.Request :=
  ⟨⟨if q.first < s.acknowledged then s.acknowledged else q.first,q.stop⟩,4⟩

def insert (s : State) (q : Request) :=
  !s.reset && decide ((lostRange s q).incoming.start < q.stop)

def writeWord (m : ByteMemory) (p : Nat) (x : BitVec 64) : ByteMemory :=
  fun i => if p ≤ i ∧ i < p+8 then (toLE 8 x.toNat).getD (i-p) 0 else m i

def mark (m : ByteMemory) (b : Nat) (s : State) (q : Request) :=
  if retryFin s q then writeWord m (b+48) (s.flags ||| 128) else m

/-- Only the unacknowledged suffix above the contiguous frontier is inserted.
    The capacity-four loss policy may cover a gap to permit retransmission. -/
def update (m : ByteMemory) (b : Nat) (s : State) (q : Request) : ByteMemory :=
  let marked := mark m b s q
  if insert s q then
    match (RangesAdd.plan (RangesAdd.active m (b+128)) (lostRange s q)).2 with
    | none => marked
    | some op => op.byteAfter marked (b+128) (RangesRemove.count m (b+128))
  else marked

def reference (m : ByteMemory) (stream request : Nat) : UInt64 × ByteMemory :=
  (0,update m stream (stateAt m stream) (requestAt m request))

end Quic.StreamLost
