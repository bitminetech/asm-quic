import Proofs.QuicOnClientHelloSpan
import Proofs.QuicOnEEPublic
import Expected.QuicOnClientHelloPublic

namespace Quic.OnClientHello
open TPRead (Wire Context PublicWire PublicContext)
open OnEE (word extension extension_size Stored Paired)
variable {c d : Context} {x y : Wire} {p q : Offers}

theorem PublicShares.size (h : PublicShares x y) : x.length = y.length := by
  induction h with
  | stop size => exact size
  | next l r size _ ih => rw [extension_size l,extension_size r,size,ih]

theorem PublicBlock.size (h : PublicBlock c d x y) : x.length = y.length := by
  induction h with
  | stop size => exact size
  | next l r size _ _ ih => rw [extension_size l,extension_size r,size,ih]

theorem public_shares (h : PublicShares x y) (n off : Nat) (prior : Option Share) :
    shares n off prior x = shares n off prior y := by
  induction h generalizing n off prior with
  | @stop a b size _ l r =>
    cases a <;> cases b <;> simp at size
    · cases n <;> rfl
    · cases n <;> simp [shares,l,r]
  | @next a b tag u v xs ys l r size _ ih =>
    cases a with
    | nil => contradiction
    | cons _ _ =>
      cases b with
      | nil => contradiction
      | cons _ _ =>
        cases n with
        | zero => rfl
        | succ n => simp [shares,l,r,size,ih]

private theorem public_common (seen : PublicOffers c d p q) (off tag : Nat)
    (other : tag ≠ 57) (data : Wire) :
    Together (PublicOffers c d) (offer p tag off data) (offer q tag off data) := by
  cases seen with
  | agree stored =>
    unfold offer
    split
    · cases e : exactList byte data with
      | none => exact .none
      | some list =>
        simp
        cases pairs list
        · exact .none
        · exact .both (PublicOffers.agree _ stored)
    · cases e : exactList word data with
      | none => exact .none
      | some list =>
        simp
        cases pairs list
        · exact .none
        · exact .both (PublicOffers.agree _ stored)
    · cases e : exactList word data with
      | none => exact .none
      | some list =>
        simp
        cases shares (list.length / 4) (off + 2) p.share list
        · exact .none
        · exact .both (PublicOffers.agree _ stored)
    · by_cases h : data.length ≤ 4080
      · simp [guard,h]
        exact .both (PublicOffers.agree _ stored)
      · simp [guard,h]
        exact .none
    · by_cases h : data.length ≤ 4080
      · simp [guard,h]
        exact .both (PublicOffers.agree _ stored)
      · simp [guard,h]
        exact .none
    · contradiction
    · exact .both (PublicOffers.agree _ stored)

theorem public_offer {tag : Nat} (same : PublicValue c d tag x y)
    (seen : PublicOffers c d p q) (off : Nat) :
    Together (PublicOffers c d) (offer p tag off x) (offer q tag off y) := by
  cases same with
  | common other eq => subst y; exact public_common seen _ _ other _
  | params id related =>
    subst tag
    cases seen with
    | @agree params stored =>
      cases e : p.params <;> rw [e] at stored <;> cases stored
      · simp [offer,e,guard]
        exact .both (PublicOffers.agree _ (.both related))
      · simp [offer,e,guard]
        exact .none
  | @keys a b id l r entries =>
    subst tag
    cases seen with
    | agree stored =>
      simp [offer,l,r,entries.size,public_shares entries]
      cases shares (b.length/4) (off+2) p.share b
      · exact .none
      · exact .both (PublicOffers.agree _ stored)
  | ignored skip =>
    have unchanged (s : Offers) (v : Wire) : offer s tag off v = some s := by
      unfold offer
      split <;> simp_all
    rw [unchanged,unchanged]
    exact .both seen

end Quic.OnClientHello
