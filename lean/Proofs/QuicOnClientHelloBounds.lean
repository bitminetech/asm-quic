import Proofs.QuicOnClientHello

namespace Quic.OnClientHello
open TPRead (Wire)
open OnEE (word word_read extension extension_size)

def ShareFits (stop : Nat) (prior : Option Share) : Prop :=
  ∀ key, prior = some key →
    key.offset + key.count ≤ stop ∧
    ((key.group = 29 ∧ key.count = 32) ∨ (key.group = 23 ∧ key.count = 65))

theorem ShareFits.extend {i j : Nat} {p : Option Share} (h : ShareFits i p) (le : i ≤ j) :
    ShareFits j p := fun k hk => ⟨Nat.le_trans (h k hk).1 le,(h k hk).2⟩

theorem chooseFits {prior : Option Share} {off : Nat} (valid : ShareFits off prior)
    (tag n : Nat) : ShareFits (off + n) (choose prior tag off n) := by
  unfold choose
  split
  · rename_i h
    intro key eq
    cases eq
    exact ⟨by simp [h.2],Or.inl ⟨rfl,rfl⟩⟩
  split
  · rename_i h
    intro key eq
    cases eq
    exact ⟨by simp [h.2.1],Or.inr ⟨rfl,rfl⟩⟩
  exact valid.extend (by omega)

theorem sharesFit {n off : Nat} {p q : Option Share} {wire : Wire}
    (valid : ShareFits off p) (h : shares n off p wire = some q) :
    ShareFits (off + wire.length) q := by
  induction n generalizing wire off p with
  | zero =>
    cases wire <;> simp [shares] at h
    exact h ▸ valid
  | succ n ih =>
    cases wire with
    | nil =>
      simp [shares] at h
      exact h ▸ valid
    | cons b bs =>
      cases e : extension (b :: bs) with
      | none => simp [shares,e] at h
      | some x =>
        obtain ⟨g,key,rest⟩ := x
        simp [shares,e] at h
        have size := extension_size e
        exact (ih (chooseFits (valid.extend (Nat.le_add_right off 4)) g key.length) h).extend
          (by omega)

theorem exactWordSpan {a b : Wire} (h : exactList word a = some b) :
    a.length = 2 + b.length := by
  cases e : word a with
  | none => simp [exactList,e] at h
  | some x =>
    obtain ⟨n,rest⟩ := x
    obtain ⟨_,_,eq,_⟩ := word_read e
    simp [exactList,e,guard] at h
    split at h
    · simp at h
      subst rest
      simp only [eq,List.length_cons]
      omega
    · contradiction

set_option maxHeartbeats 1500000 in
theorem offerFits {p q : Offers} {tag off : Nat} {v : Wire}
    (valid : ShareFits off p.share) (h : offer p tag off v = some q) :
    ShareFits (off + v.length) q.share := by
  have prior := valid.extend (Nat.le_add_right off v.length)
  unfold offer at h
  split at h
  · cases e : exactList byte v with
    | none => simp [e] at h
    | some vs => cases z : pairs vs <;> simp [e,z] at h; subst q; exact prior
  · cases e : exactList word v with
    | none => simp [e] at h
    | some gs => cases z : pairs gs <;> simp [e,z] at h; subst q; exact prior
  · cases e : exactList word v with
    | none => simp [e] at h
    | some ks =>
      cases z : shares (ks.length/4) (off+2) p.share ks with
      | none => simp [e,z] at h
      | some k =>
        simp [e,z] at h
        subst q
        have := exactWordSpan e
        exact (sharesFit (valid.extend (Nat.le_add_right off 2)) z).extend (by omega)
  · by_cases hv : v.length ≤ 4080 <;> simp [guard,hv] at h <;> try contradiction
    subst q
    exact prior
  · by_cases hv : v.length ≤ 4080 <;> simp [guard,hv] at h <;> try contradiction
    subst q
    exact prior
  · cases hv : p.params <;> simp [guard,hv] at h <;> try contradiction
    subst q
    exact prior
  · simp at h
    subst q
    exact prior

theorem scanFits {n off : Nat} {p q : Offers} {wire : Wire}
    (valid : ShareFits off p.share) (h : scan n off p wire = some q) :
    ShareFits (off + wire.length) q.share := by
  induction n generalizing wire off p with
  | zero =>
    cases wire <;> simp [scan] at h
    subst q
    exact valid
  | succ n ih =>
    cases wire with
    | nil =>
      simp [scan] at h
      subst q
      exact valid
    | cons b bs =>
      cases e : extension (b :: bs) with
      | none => simp [scan,e] at h
      | some x =>
        obtain ⟨g,value,rest⟩ := x
        cases step : offer p g (off+4) value with
        | none => simp [scan,e,step] at h
        | some seen =>
          simp [scan,e,step] at h
          have size := extension_size e
          exact (ih (offerFits (valid.extend (Nat.le_add_right off 4)) step) h).extend (by omega)

end Quic.OnClientHello
