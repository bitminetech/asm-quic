import Proofs.QuicOnStopSendingDeterministic

namespace Quic.OnStopSending

open Quic.HeapAlloc
open Quic.PeerStream.Registered (Agree)

variable {n stream : Nat} {x y : Bytes} {h : Heap x n} {d : Heap y n}
variable {tx rx : List Nat}

theorem chainUnique (xs ys : List Nat)
    (left : ∀ i off : Nat, xs[i]? = some off → 0 < off)
    (right : ∀ i off : Nat, ys[i]? = some off → 0 < off)
    (head : xs.headD 0 = ys.headD 0)
    (link : ∀ i off : Nat, xs[i]? = some off → ys[i]? = some off →
      (xs[i+1]?).getD 0 = (ys[i+1]?).getD 0) : xs = ys := by
  have lift (j : Nat) (eq : (xs[j]?).getD 0 = (ys[j]?).getD 0) : xs[j]? = ys[j]? := by
    cases a : xs[j]? <;> cases b : ys[j]? <;>
      simp only [a,b,Option.getD_some,Option.getD_none] at eq
    · rfl
    · have := right _ _ b; omega
    · have := left _ _ a; omega
    · exact congrArg some eq
  apply List.ext_getElem?
  intro i
  induction i with
  | zero =>
    apply lift
    cases xs <;> cases ys <;> exact head
  | succ i ih =>
    cases a : xs[i]? with
    | none =>
      have b := ih.symm.trans a
      rw [List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp a; omega),
          List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp b; omega)]
    | some off => exact lift _ (link _ _ a (ih.symm.trans a))

theorem sendUnique (fit : stream + 352 ≤ n) (same : Agree n x y)
    (left : StreamDrop.Chain h stream tx) (right : StreamDrop.Chain d stream rx) :
    tx = rx := by
  apply chainUnique tx rx
  · exact fun _ _ e => (StreamDrop.chain_payload_bounds left (List.mem_of_getElem? e)).1
  · exact fun _ _ e => (StreamDrop.chain_payload_bounds right (List.mem_of_getElem? e)).1
  · exact left.head.symm.trans ((same.read (k := StreamDrop.headField stream) (w := 8)
      (by unfold StreamDrop.headField; omega)).trans right.head)
  · intro i off l r
    have ok := (StreamDrop.chain_payload_bounds left (List.mem_of_getElem? l)).2.1
    exact (left.links _ _ l).symm.trans ((same.read (k := off + StreamDrop.nextOffset) (w := 8)
      (by exact ok)).trans (right.links _ _ r))

theorem pendingUnique (fit : stream + 352 ≤ n) (same : Agree n x y)
    (left : StreamDropRx.Chain h stream tx) (right : StreamDropRx.Chain d stream rx) :
    tx = rx := by
  apply chainUnique tx rx
  · exact fun _ _ e => (StreamDropRx.chain_payload_bounds left (List.mem_of_getElem? e)).1
  · exact fun _ _ e => (StreamDropRx.chain_payload_bounds right (List.mem_of_getElem? e)).1
  · exact left.head.symm.trans ((same.read (k := StreamDropRx.headField stream) (w := 8)
      (by unfold StreamDropRx.headField; omega)).trans right.head)
  · intro i off l r
    have ok := (StreamDropRx.chain_payload_bounds left (List.mem_of_getElem? l)).2.1
    exact (left.links _ _ l).symm.trans ((same.read (k := off + StreamDropRx.nextOffset) (w := 8)
      (by exact ok)).trans (right.links _ _ r))

namespace Registered

open Quic.PeerStream.Registered (SameOutcome)

theorem sameResult {b c : Buffers} {u v : Bytes} (r : Resources b x) (s : Resources c y)
    (o : Owned r) (j : Owned s) (ext : b.extent = c.extent)
    (arena : Agree b.extent (view x b.state) (view y c.state))
    (req : Agree 24 (view x b.request) (view y c.request))
    (left : Outcome r o u) (right : Outcome s j v) :
    SameOutcome b.extent (resolved r) (resolved s) ∧ Agree b.extent u v := by
  have same : SameOutcome b.extent (resolved r) (resolved s) :=
    PeerStream.Registered.sameReference r.peer s.peer ext arena (fun i hi => req i (by omega))
  have code : r.errorCode.val = s.errorCode.val := by
    rw [← r.value,← s.value]
    apply StreamDropRx.readLE_agree
    intro i hi
    simpa only [view,Nat.add_assoc] using req (16+i) (by omega)
  obtain ⟨one,p,h₁⟩ := left.reference
  obtain ⟨two,q,h₂⟩ := right.reference
  rw [← ext] at h₂ q
  refine ⟨same,Agree.trans h₁ (Agree.trans ?_ fun i hi => (h₂ i hi).symm)⟩
  unfold Result at p q
  rw [← same.offset] at q
  by_cases z : (resolved r).offset = 0
  · rw [if_pos z] at p q
    rw [p,q]; exact same.arena
  rw [if_neg z] at p q
  have fit := (selected_bounds r z).1
  have bit : StreamResetLocal.flags (resolved r).arena (resolved r).offset =
      StreamResetLocal.flags (resolved s).arena (resolved r).offset :=
    congrArg (BitVec.ofNat 64) (same.arena.read (k := StreamDrop.flagsField (resolved r).offset)
      (w := 8) (by unfold StreamDrop.flagsField; omega))
  unfold StreamResetLocal.already at p q
  rw [← bit] at q
  split at p
  next yes => rw [if_pos yes] at q; rw [p,q]; exact same.arena
  next no =>
    rw [if_neg no] at q
    obtain ⟨k,_,grant⟩ := changeQueues o z
    obtain ⟨l,identity,other⟩ := changeQueues j (by rw [← same.offset]; exact z)
    have updated : Agree b.extent (update (resolved r) r.errorCode) (update (resolved s) s.errorCode) := by
      unfold update
      rw [← same.offset,← bit,← code]
      exact ((same.arena.write _).write _).write _
    have chains : o.tx = j.tx ∧ o.rx = j.rx := by
      clear identity
      revert l
      rw [← ext,← same.offset]
      intro l other
      exact ⟨sendUnique fit updated grant.send other.send,
        pendingUnique fit updated grant.pending other.pending⟩
    rw [← chains.1,← chains.2] at q
    exact dropAgree fit updated p q

end Registered
end Quic.OnStopSending
