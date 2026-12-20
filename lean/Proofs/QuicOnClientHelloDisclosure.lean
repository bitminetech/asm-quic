import Proofs.QuicOnClientHelloPublic

namespace Quic.OnClientHello
open TPRead (Wire Context PublicWire PublicContext)
open OnEE (extension Paired Stored)
variable {c d : Context} {x y : Wire} {p q : Offers}

theorem public_scan (h : PublicBlock c d x y) (seen : PublicOffers c d p q) (n off : Nat) :
    Together (PublicOffers c d) (scan n off p x) (scan n off q y) := by
  induction h generalizing n off p q with
  | @stop a b size _ l r =>
    cases a <;> cases b <;> simp at size
    · cases n <;> exact .both seen
    · cases n <;> simp [scan,l,r] <;> exact .none
  | @next a b tag u v xs ys l r size same _ ih =>
    cases a with
    | nil => contradiction
    | cons _ _ =>
      cases b with
      | nil => contradiction
      | cons _ _ =>
        cases n with
        | zero => exact .none
        | succ n =>
          have linked := public_offer same seen (off+4)
          simp [scan,l,r,size]
          generalize offer p tag (off+4) u = left at linked ⊢
          generalize offer q tag (off+4) v = right at linked ⊢
          cases linked with
          | none => exact .none
          | both before => exact ih before _ _

theorem Prefix.result {n : Nat} {suites exts : Wire} (h : Prefix x n suites exts) :
    parse x = (do
      let values ← decode (pairs suites)
      decode (scan (exts.length/4) (41+n) {cipher := values.contains 0x1301} exts)) := by
  cases h with
  | read legacy sid size enough methods method block =>
    simp [parse,legacy,sid,size,methods,method,block,Nat.not_lt.mpr enough,decode,
      Bind.bind,Except.bind,pure,Except.pure]

theorem PublicOffers.refl (c : Context) (p : Offers) : PublicOffers c c p p := by
  have same : Stored c c p.params p.params := by
    cases p.params with
    | none => exact .empty
    | some xs => exact .both (PublicWire.refl c xs)
  exact .agree p same

theorem public_parse (h : PublicMessage c d x y) :
    Paired (PublicOffers c d) (parse x) (parse y) := by
  cases h with
  | same eq wire =>
    subst d y
    cases parse x
    · exact .rejected _
    · exact .accepted (PublicOffers.refl _ _)
  | @body n suites a b l r block =>
    rw [l.result,r.result,block.size]
    cases pairs suites with
    | none => exact .rejected _
    | some values =>
      let start : Offers := {cipher := values.contains 0x1301}
      have paired := public_scan block (p := start) (.agree start .empty) (b.length/4) (41+n)
      change Together _ (scan _ _ start a) (scan _ _ start b) at paired
      change Paired _ (decode (scan (b.length/4) (41+n) start a))
        (decode (scan (b.length/4) (41+n) start b))
      generalize scan (b.length/4) (41+n) start a = lhs at paired ⊢
      generalize scan (b.length/4) (41+n) start b = rhs at paired ⊢
      cases paired with
      | none => exact .rejected _
      | both same => exact .accepted same

def ResultRelated (c d : Context) (a b : Selection × Wire) : Prop :=
  a.1 = b.1 ∧ PublicWire c d a.2 b.2

theorem public_decision (h : PublicOffers c d p q) (retry : Bool) :
    Paired (ResultRelated c d) (decideOffer retry p) (decideOffer retry q) := by
  cases h with
  | @agree params stored =>
    dsimp only [decideOffer]
    split
    · exact .rejected _
    split
    · exact .rejected _
    split
    · exact .rejected _
    have group : selectGroup retry {p with params} = selectGroup retry p := rfl
    rw [group]
    cases e : p.params <;> rw [e] at stored <;> cases stored
    · exact .rejected _
    · cases selectGroup retry p
      · exact .rejected _
      · exact .accepted ⟨rfl,by assumption⟩

theorem public_prepare (h : PublicMessage c d x y) (retry : Bool) :
    Paired (ResultRelated c d) (prepare retry x) (prepare retry y) := by
  have paired := public_parse h
  unfold prepare
  generalize parse x = left at paired ⊢
  generalize parse y = right at paired ⊢
  cases paired with
  | rejected => exact .rejected _
  | accepted same => exact public_decision same retry

theorem public_status (s t : State) (ctx : PublicContext c d)
    (same : PublicMessage c d x y) (retry : Bool) :
    (reference c retry s x).1 = (reference d retry t y).1 := by
  have paired := public_prepare same retry
  unfold reference
  generalize prepare retry x = left at paired ⊢
  generalize prepare retry y = right at paired ⊢
  cases paired with
  | rejected => rfl
  | @accepted left right related =>
    have status := (TPRead.public_status s.transport t.transport ctx related.2).1
    simp only [status]
    split <;> rfl

end Quic.OnClientHello
