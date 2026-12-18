import Expected.QuicPeerStreamPlan
import Proofs.QuicPeerStreamCount
import Proofs.QuicPeerStreamProgress

namespace Quic.PeerStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

theorem cost_append (es fs : List Observation) : cost (es ++ fs) = cost es + cost fs := by
  simp [cost]

theorem cost_one (e : Observation) : cost [e] = e.cost := by simp [cost]

theorem cost_steps (es : List Event) : cost (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,← List.singleton_append,cost_append,cost_one,ih,List.length_cons]
    exact Nat.add_comm _ _

theorem budget_one (l : Layout) (n : Nat) : turnBudget l ≤ loopBudget l n := by
  unfold loopBudget
  rw [Nat.succ_mul]
  omega

theorem budget_step {l : Layout} {n : Nat} (ok : n+1 ≤ l.count) :
    loopBudget l n = loopBudget l (n+1) + turnBudget l := by
  unfold loopBudget
  rw [show l.count - n = l.count - (n+1) + 1 by omega, Nat.succ_mul]

variable {b : Buffers} {p : Profile} {orig mem out y : Bytes} {i j : Nat}

theorem advanceModel (a : Resources b orig) (g : Geometry p b) (ok : i < 2^60)
    (same : Agree b.extent (view mem b.state)
      (StreamNew.result a.layout y (encode a.layout (initiator a) i)))
    (pick : StreamNew.selected a.layout y = some (j * StreamAt.stride))
    (store : out = Quic.StreamFree.Registered.written mem
      (connPtr a + 2160) (BitVec.ofNat 64 (i+1))) :
    Agree b.extent (view out b.state) (add a.layout y (initiator a) i j) := by
  subst out
  rw [add_eq y j (decoded a.input.bounds (initiatorBound a) ok)]
  unfold StreamNew.result at same
  rw [pick] at same
  simp only [Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide)] at same
  exact countUpdate g a ok same

end Quic.PeerStream.Registered
