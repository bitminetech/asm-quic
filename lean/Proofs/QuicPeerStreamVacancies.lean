import Expected.QuicPeerStreamDisclosure
import Proofs.QuicPeerStreamDecisions

namespace Quic.PeerStream.Registered

open Quic.HeapAlloc
variable {x y : Bytes} {l : Layout} {n k i bit : Nat} {xs ys : List Nat}

theorem usedAfter (d : Directory l n x xs) (b : bit < 2) (ok : k < 2^60)
    (pick : StreamNew.selected l x = some (i * StreamAt.stride)) :
    readLE (add l x bit k i) (l.base.slot i + 4) 4 = 1 := by
  cases (d.insert b ok pick).chain with
  | cons _ _ live _ _ => exact live

theorem otherAfter (d : Directory l n x xs) (b : bit < 2) (ok : k < 2^60)
    (pick : StreamNew.selected l x = some (i * StreamAt.stride)) {j : Nat} (diff : j ≠ i) :
    readLE (add l x bit k i) (l.base.slot j + 4) 4 = readLE x (l.base.slot j + 4) 4 := by
  have dec := decoded d.bounds b ok
  have made := StreamNew.created (d.request dec) pick
  have low := StreamNew.root_before d.bounds j
  rw [add_eq x i dec]
  refine Eq.trans (StreamDropRx.write_other _ _ _ _ (.inl ?_)) ?_
  · unfold countWrite
    unfold StreamFree.Layout.root at low
    dsimp only
    omega
  apply StreamDropRx.readLE_agree
  intro a ha
  apply made.frame
  · unfold StreamFree.Layout.slot StreamAt.slotOffset StreamAt.stride
    omega
  · omega

theorem SameVacancies.plan_eq (h : SameVacancies l x y) (d : Directory l n x xs)
    (d' : Directory l n y ys) (b : bit < 2) (later : Nat) (ok : k + later < 2^60) :
    plan l bit x k later = plan l bit y k later := by
  induction later generalizing x y xs ys k with
  | zero =>
    rw [plan,plan,StreamNew.public_selection h]
  | succ later ih =>
    have eq := StreamNew.public_selection h
    rw [plan,plan,← eq]
    cases pick : StreamNew.selected l x with
    | none => rfl
    | some off =>
      obtain ⟨j,rfl,_⟩ := StreamNew.first pick
      have second := eq.symm.trans pick
      have now : k < 2^60 := by omega
      simp only [Nat.mul_div_cancel _ (show 0 < StreamAt.stride by decide)]
      apply congrArg (Plan.more _)
      apply ih _ (d.insert b now pick) (d'.insert b now second) (by omega)
      intro i hi
      by_cases diff : i = j
      · subst i; rw [usedAfter d b now pick,usedAfter d' b now second]
      · rw [otherAfter d b now pick diff,otherAfter d' b now second diff]
        exact h _ hi

theorem Public.param_eq {b c : Buffers} {r : Resources b x} {q : Resources c y}
    (h : Public r q) (i : Nat) (valid : i ∈ [16,2152,2160,2168]) :
    param r i = param q i := h.params i valid

theorem Public.found_eq {b c : Buffers} {r : Resources b x} {q : Resources c y}
    (h : Public r q) : found r = found q := by
  unfold found lookupSlots
  rw [h.list,h.query]

theorem Public.attempts_eq {b c : Buffers} {r : Resources b x} {q : Resources c y}
    (h : Public r q) (start : param r 2160 ≤ ordinal r) : attempts r = attempts q := by
  have data := q.input.directory
  rw [← h.layout] at data
  have ext := congrArg Buffers.extent h.buffers
  rw [← ext] at data
  have same := h.vacant.plan_eq r.input.directory data
    (initiatorBound r) (ordinal r - param r 2160)
    (k := param r 2160) (by have := ordinalBound r;omega)
  unfold attempts before
  rw [same,h.param_eq 2160 (by decide),h.layout]
  unfold ordinal initiator
  rw [h.query]

end Quic.PeerStream.Registered
