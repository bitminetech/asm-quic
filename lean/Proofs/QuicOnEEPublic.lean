import Proofs.QuicOnEE
import Expected.QuicOnEEPublic
import Proofs.QuicTPReadPublic

namespace Quic.OnEE
open TPRead (Wire Context State PublicWire PublicContext)
variable {c d : Context} {p q : Pending} {a b : Wire}

theorem PublicBlock.size (h : PublicBlock c d a b) : a.length = b.length := by
  induction h with
  | stop size => exact size
  | next l r size _ _ _ ih => rw [extension_size l, extension_size r, size, ih]

theorem public_accept {tag : Nat} {v w : Wire}
    (seen : PublicPending c d p q) (alpn : tag = 16 → v = w)
    (tp : tag = 57 → PublicWire c d v w) :
    Paired (PublicPending c d) (accept p tag v) (accept q tag w) := by
  obtain ⟨flag,params⟩ := seen
  by_cases ha : tag = 16
  · subst tag
    have := alpn rfl
    subst w
    simp only [accept, flag]
    split
    · exact .rejected _
    split
    · exact .rejected _
    exact .accepted ⟨rfl,params⟩
  by_cases ht : tag = 57
  · subst tag
    cases hp : p.params <;> cases hq : q.params <;>
      rw [hp,hq] at params <;> cases params
    · simp [accept,hp,hq]
      exact .accepted ⟨flag,.both (tp rfl)⟩
    · simp [accept,hp,hq]
      exact .rejected _
  have skip (s : Pending) (x : Wire) : accept s tag x = .ok s := by
    unfold accept
    split <;> simp_all
  rw [skip,skip]
  exact .accepted ⟨flag,params⟩

theorem public_finish (seen : PublicPending c d p q) :
    Paired (PublicWire c d) (finish p) (finish q) := by
  obtain ⟨flag,params⟩ := seen
  simp only [finish,flag]
  split
  · cases hp : p.params <;> cases hq : q.params <;>
      rw [hp,hq] at params <;> cases params
    · exact .rejected _
    · exact .accepted (by assumption)
  · exact .rejected _

theorem public_scan (same : PublicBlock c d a b) (seen : PublicPending c d p q) (n : Nat) :
    Paired (PublicWire c d) (scan n p a) (scan n q b) := by
  induction same generalizing n p q with
  | @stop a b size _ l r =>
    cases a <;> cases b <;> simp at size
    · cases n <;> exact public_finish seen
    · cases n <;> simp [scan,l,r] <;> exact .rejected _
  | @next a b tag v w xs ys l r _ alpn tp _ ih =>
    cases a with
    | nil => contradiction
    | cons _ _ =>
      cases b with
      | nil => contradiction
      | cons _ _ =>
        cases n with
        | zero => exact .rejected _
        | succ n =>
          have paired := public_accept seen alpn tp
          simp only [scan,l,r]
          generalize accept p tag v = u at paired ⊢
          generalize accept q tag w = z at paired ⊢
          cases paired with
          | accepted h => exact ih h n
          | rejected => exact .rejected _

theorem public_parameters (same : PublicMessage c d a b) :
    Paired (PublicWire c d) (parameters a) (parameters b) := by
  cases same with
  | short _ l r =>
    simp only [parameters,l,r]
    exact .rejected _
  | body l r size valid =>
    simp only [parameters,l,r,← size]
    split
    · exact public_scan (valid (by assumption)) ⟨rfl,.empty⟩ _
    · exact .rejected _

theorem public_status (s t : State) (ctx : PublicContext c d) (same : PublicMessage c d a b) :
    (reference c s a).1 = (reference d t b).1 := by
  have h := public_parameters same
  unfold reference
  generalize parameters a = x at h ⊢
  generalize parameters b = y at h ⊢
  cases h with
  | rejected => rfl
  | accepted data => exact (TPRead.public_status s t ctx data).1

end Quic.OnEE
