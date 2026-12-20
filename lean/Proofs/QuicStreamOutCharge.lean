import Proofs.QuicStreamOutUpdate
import Proofs.QuicStreamOutFlow
import Proofs.QuicStreamOutFinish

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved subvalid)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

variable {p : Profile} {b : Buffers} {orig m t : Bytes} {q : State}
    {job : Transfer} {ans : StreamFrame.Result} {n : Nat} {v : Address}

def addStream (q : State) (n : Nat) := {q with sent := q.sent+n}
def addConnection (q : State) (n : Nat) := {q with connSent := q.connSent+n}
def markFin (q : State) := {q with flags := q.flags ||| 32}
def bill (q : State) (n : Nat) := addConnection (addStream q n) n

def billed (q : State) (job : Transfer) (n : Nat) :=
  if n < job.count then bill q n
  else if job.fin then markFin (bill q n) else bill q n

theorem sentWrite (p : Profile) (b : Buffers) : writes p b (b.stream+104) 8 :=
  .inl ⟨⟨b.stream+104,8⟩,by simp [Buffers.changed],includes (Nat.le_refl 8)⟩

theorem chargeWrite (p : Profile) (b : Buffers) : writes p b (b.connection+2120) 8 :=
  .inl ⟨⟨b.connection+2120,8⟩,by simp [Buffers.changed],includes (Nat.le_refl 8)⟩

theorem DataView.addStream (h : DataView p b orig m q) (g : Geometry p b)
    (count : v.toNat = q.sent+n) :
    DataView p b orig (Quic.StreamFree.Registered.written m (b.stream+104) v) (addStream q n) := by
  have pos : (b.stream+48).toNat = b.stream.toNat+48 := g.streamWordNat (i := 48) (by decide)
  have later : (b.stream+104).toNat = b.stream.toNat+104 := g.streamWordNat (i := 104) (by decide)
  have := g.chargeBelow
  refine h.update g ?_ ((wordPreserved _ _ _ _ (.inr (by omega))).trans h.flags)
    ((congrArg BitVec.toNat (wordWritten _ _ _)).trans count)
    ((congrArg BitVec.toNat (wordPreserved _ _ _ _ (.inr (by omega)))).trans h.charged)
    (preserveLosses h g (by omega))
  intro x clean
  exact if_neg (clean ⟨b.stream+104,8⟩ (by simp [Buffers.changed]))

theorem DataView.addConnection (h : DataView p b orig m q) (g : Geometry p b)
    (count : v.toNat = q.connSent+n) :
    DataView p b orig (Quic.StreamFree.Registered.written m (b.connection+2120) v) (addConnection q n) := by
  have pos : (b.stream+48).toNat = b.stream.toNat+48 := g.streamWordNat (i := 48) (by decide)
  have later : (b.stream+104).toNat = b.stream.toNat+104 := g.streamWordNat (i := 104) (by decide)
  have := g.chargeBelow
  refine h.update g ?_ ((wordPreserved _ _ _ _ (.inl (by omega))).trans h.flags)
    ((congrArg BitVec.toNat (wordPreserved _ _ _ _ (.inl (by omega)))).trans h.sent)
    ((congrArg BitVec.toNat (wordWritten _ _ _)).trans count)
    (preserveLosses h g (by omega))
  intro x clean
  exact if_neg (clean ⟨b.connection+2120,8⟩ (by simp [Buffers.changed]))

theorem sentCount (within : Within b.q q) (eq : frameResult b orig q job = ans)
    (ok : reply ans = .sent) : ans.report.1 ≤ job.count := by
  cases ans with
  | sent plan xs =>
    have attempt := attemptFrame b orig q job
    rw [eq] at attempt
    exact (written within attempt).count
  | _ => contradiction

theorem freshEffect (within : Within b.q q) (eq : frameResult b orig q (freshJob b q) = ans)
    (run : ¬ ((freshJob b q).count = 0 ∧ (freshJob b q).fin = false)) :
    fresh b.q (originalView b orig) q =
      if reply ans = .sent then billed (afterFrame b q (freshJob b q) ans) (freshJob b q) ans.report.1
      else q := by
  have attempt := attemptFrame b orig q (freshJob b q)
  rw [eq] at attempt
  change ¬ (allowance b.q q = 0 ∧ wantFin b.q q = false) at run
  unfold fresh
  rw [if_neg run]
  change StreamOut.attempt b.q (originalView b orig) q q.sent (allowance b.q q) (wantFin b.q q) = _ at attempt
  rw [attempt]
  cases ans with
  | sent plan xs =>
    have sent := written within attempt
    have last : plan.fin = true ↔ (freshJob b q).fin = true ∧ plan.count = (freshJob b q).count := sent.last
    have fit : plan.count ≤ (freshJob b q).count := sent.count
    simp only [reply,if_true,billed,StreamFrame.Result.report]
    by_cases short : plan.count < (freshJob b q).count
    · rw [if_pos short,if_neg (fun h => Nat.ne_of_lt short (last.mp h).2)]
      rfl
    rw [if_neg short]
    by_cases wants : (freshJob b q).fin = true
    · rw [if_pos wants,if_pos (last.mpr ⟨wants,by omega⟩)]
      rfl
    · rw [if_neg wants,if_neg (fun h => wants (last.mp h).1)]
      rfl
  | _ => rfl

end Quic.StreamOut.Registered
