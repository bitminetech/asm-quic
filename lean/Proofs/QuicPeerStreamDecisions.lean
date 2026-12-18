import Proofs.QuicPeerStreamIteration
import Proofs.QuicPeerStreamHit

namespace Quic.PeerStream.Registered

open Quic.HeapAlloc
variable {b : Buffers} {mem : Bytes}

def before (r : Resources b mem) := view mem b.state
def attempts (r : Resources b mem) := plan r.layout (initiator r) (before r)
    (param r 2160) (ordinal r - param r 2160)
def peerRun (r : Resources b mem) :=
  if ordinal r < param r 2160 then Outcome.mk (before r) 0 0
  else openThrough r.layout (initiator r) (before r) (param r 2160) (ordinal r - param r 2160)
def peerResult (r : Resources b mem) :=
  if param r 2168 ≤ ordinal r then Outcome.mk (before r) 4 0 else peerRun r
def localResult (r : Resources b mem) :=
  Outcome.mk (before r) (if ordinal r < param r 2152 then 0 else 5) 0

theorem missingResult (r : Resources b mem) :
    missing r.layout (before r) r.id.val =
      if initiator r = param r 16 then localResult r else peerResult r := rfl

theorem ordinalLT (r : Resources b mem) (d : Nat) :
    (BitVec.ofNat 64 (ordinal r) < BitVec.ofNat 64 (param r d)) ↔ ordinal r < param r d :=
  wordLT (by have := ordinalBound r; omega) (paramBound r d)

theorem fullLimit (r : Resources b mem) :
    (BitVec.ofNat 64 (param r 2168) ≤ BitVec.ofNat 64 (ordinal r)) ↔ param r 2168 ≤ ordinal r := by
  rw [← BitVec.not_lt,ordinalLT, Nat.not_lt]

theorem roleNE (r : Resources b mem) :
    (BitVec.ofNat 64 (initiator r) ≠ BitVec.ofNat 64 (param r 16)) ↔ initiator r ≠ param r 16 :=
  wordNE (by have := initiatorBound r; omega) (paramBound r 16)

theorem referenceSplit (r : Resources b mem) :
    expected r = if 2 ≤ r.id.val % 4 then Outcome.mk (before r) 4 0
    else match found r with
      | some slot => Outcome.mk (before r) 0 (r.layout.base.slot slot.index.toNat)
      | none => missing r.layout (before r) r.id.val := by
  unfold expected reference found lookupSlots before
  split <;> rfl

theorem budget_empty (l : Layout) (n : Nat) : loopBudget l n ≤ loopBudget l 0 := by
  unfold loopBudget
  exact Nat.mul_le_mul_right _ (by omega)

end Quic.PeerStream.Registered
