import Proofs.QuicStreamFrameEffect
import Proofs.QuicStreamFrameRoute

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open MayElicit.Contract (Observations)

structure Completed {S : Type} (cpu : Engine S) (p : Profile) (b : Buffers) (c : Children S)
    (memory : S → Bytes) (restores : S → Prop) (status : S → Address → Prop)
    (s : S) (es : List (Observation c.Log)) (t : S) : Prop where
  route : Route cpu p b c es s t
  first : First cpu p b c s t
  unique : ∀ u, First cpu p b c s u → t = u
  abi : restores t
  value : status t (BitVec.ofNat 64 (answer b (memory s)).status)
  effect : Effect p b (memory s) (memory t) (answer b (memory s))

theorem costAppend {α : Type} (charge : α → Nat) (xs ys : List (Observation α)) :
    cost charge (xs ++ ys) = cost charge xs + cost charge ys := by
  simp [cost]

theorem costSteps {α : Type} (charge : α → Nat) (es : List Event) :
    cost charge (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons _ _ ih => simp [cost] at *; omega

def gateCharge {α : Type} (charge : α → Nat) : Sum Observations α → Nat :=
  Sum.elim List.length charge

theorem costGate {α : Type} (charge : α → Nat) (log : Observations) :
    cost (gateCharge charge) [.nested .admission (.inl log)] = log.length :=
  Nat.add_zero _

end Quic.StreamFrame.Registered
