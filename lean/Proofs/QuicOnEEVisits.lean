import Proofs.QuicOnEEWalk
import Expected.QuicOnEEProtocol

namespace Quic.OnEE.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.TPRead (Wire)

abbrev NestedLog (α : Type) :=
  Sum (List Rd16.TraceEvent) (Sum (List AlpnLibp2p.Access) α)

def charge {α : Type} (rest : α → Nat) : NestedLog α → Nat
  | .inl es => es.length
  | .inr (.inl es) => es.length
  | .inr (.inr log) => rest log

def newMark (mark : Address) (item : Address × Visit) : Address :=
  match item.2 with
  | .parameters => item.1+4
  | _ => mark

def finalMark (mark : Address) (path : Itinerary) := path.foldl newMark mark

theorem costAppend {α : Type} (count : α → Nat) (l r : List (Observation α)) :
    cost count (l ++ r) = cost count l + cost count r := by
  simp only [cost,List.map_append,List.sum_append]

theorem costSteps {α : Type} (count : α → Nat) (es : List Event) :
    cost count (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem itineraryCost {α : Type} (count : α → Nat)
    (events : Address × Visit → List (Observation α))
    (bound : ∀ x, cost count (events x) ≤ 400) (path : Itinerary) :
    cost count (path.flatMap events) ≤ 400 * path.length := by
  induction path with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.flatMap_cons,costAppend,List.length_cons]
    have := bound x
    omega

theorem emptyExtension {xs : Wire} (size : xs.length / 4 ≤ 0) : extension xs = none := by
  cases h : extension xs with
  | none => rfl
  | some v =>
    obtain ⟨tag,value,tail⟩ := v
    have := extension_size h
    omega

theorem scan_empty (n : Nat) (q : Pending) (cur : Address) :
    scan n q [] = finish q ∧ walk n q cur [] = [(cur,closeVisit q)] := by
  cases n <;> exact ⟨rfl,rfl⟩

theorem scan_broken {wire : Wire} (n : Nat) (q : Pending) (cur : Address)
    (live : wire ≠ []) (invalid : extension wire = none) :
    scan n q wire = .error malformed ∧ walk n q cur wire = [(cur,.broken wire.length)] := by
  cases wire with
  | nil => contradiction
  | cons _ _ => cases n <;> simp [scan,walk,invalid]

theorem scan_more {wire value xs : Wire} {tag : Nat} (n : Nat) (q : Pending) (cur : Address)
    (read : extension wire = some (tag,value,xs)) :
    scan (n+1) q wire = (match accept q tag value with
      | .error code => .error code
      | .ok next => scan n next xs) ∧
    walk (n+1) q cur wire = (cur,visit q tag value) ::
      (match accept q tag value with
      | .error _ => []
      | .ok next => walk n next (endOf (cur+4) value) xs) := by
  cases wire with
  | nil => contradiction
  | cons _ _ => simp only [scan,walk,read];exact ⟨rfl,rfl⟩

end Quic.OnEE.Registered
