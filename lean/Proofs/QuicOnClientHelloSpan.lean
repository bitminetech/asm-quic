import Proofs.QuicOnClientHelloBounds

namespace Quic.OnClientHello
open TPRead (Wire)
open OnEE (word word_read)

private theorem decoded {α β : Type} {a : Option α} {f : α → Except Nat β} {r : β}
    (h : (decode a >>= f) = .ok r) : ∃ x, a = some x ∧ f x = .ok r := by
  cases a with
  | none => contradiction
  | some x => exact ⟨x,rfl,h⟩

set_option maxHeartbeats 1600000 in
theorem parse_span {wire : Wire} {q : Offers} (h : parse wire = .ok q) :
    ∃ n suites exts, wire.length = 41 + n + exts.length ∧
      scan (exts.length/4) (41+n) {cipher := (suites : List Nat).contains 0x1301} exts = some q := by
  unfold parse at h
  obtain ⟨⟨legacy,xs⟩,h1,h⟩ := decoded h
  dsimp only at h
  split at h
  · contradiction
  obtain ⟨⟨sid,ys⟩,h2,h⟩ := decoded h
  dsimp only at h
  split at h
  · contradiction
  obtain ⟨⟨n,body⟩,h3,h⟩ := decoded h
  dsimp only at h
  split at h
  · contradiction
  obtain ⟨suites,_,h⟩ := decoded h
  obtain ⟨⟨methods,zs⟩,h4,h⟩ := decoded h
  dsimp only at h
  split at h
  · contradiction
  obtain ⟨⟨method,tail⟩,h5,h⟩ := decoded h
  dsimp only at h
  split at h
  · contradiction
  obtain ⟨exts,h6,h⟩ := decoded h
  refine ⟨n,suites,exts,?_,?_⟩
  · obtain ⟨_,_,eq1,_⟩ := word_read h1
    obtain ⟨_,eq2,_⟩ := byte_read h2
    obtain ⟨_,_,eq3,_⟩ := word_read h3
    obtain ⟨_,eq4,_⟩ := byte_read h4
    obtain ⟨_,eq5,_⟩ := byte_read h5
    have eq6 := exactWordSpan h6
    replace eq2 := congrArg List.length eq2
    replace eq4 := congrArg List.length eq4
    simp only [eq1,eq3,eq5,List.length_drop,List.length_cons] at eq2 eq4 ⊢
    omega
  · unfold decode at h
    split at h
    · contradiction
    cases h
    assumption

theorem parseFits {wire : Wire} {q : Offers} (h : parse wire = .ok q) :
    ShareFits wire.length q.share := by
  obtain ⟨n,suites,exts,size,scanned⟩ := parse_span h
  rw [size]
  exact scanFits (fun _ eq => by contradiction) scanned

theorem prepareShare {wire params : Wire} {sent : Bool} {key : Share}
    (h : prepare sent wire = .ok (.accept key,params)) :
    key.offset + key.count ≤ wire.length ∧
    ((key.group = 29 ∧ key.count = 32) ∨ (key.group = 23 ∧ key.count = 65)) := by
  cases e : parse wire with
  | error => simp [prepare,e,Except.bind] at h
  | ok q =>
    have valid := parseFits e
    simp only [prepare,e,Except.bind] at h
    dsimp only [decideOffer] at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · cases s : selectGroup sent q with
      | error code => rw [s] at h; contradiction
      | ok choice =>
        rw [s] at h
        change Except.ok (ε := Nat) (choice,_) = Except.ok (Selection.accept key,params) at h
        cases h
        apply valid
        dsimp only [selectGroup] at s
        split at s
        · cases s
          assumption
        · split at s
          · contradiction
          split at s
          · cases s
          split at s <;> cases s
    · contradiction

end Quic.OnClientHello
