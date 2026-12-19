import Proofs.QuicTPReadIteration

namespace Quic.TPRead.Registered

/-- Stop at the first rejected field or at the empty suffix. The required
    transport parameters are checked separately at the empty suffix. -/
inductive Scan (c : Context) : Pending → Wire → Option Pending → Prop where
  | empty {q} : Scan c q [] (some q)
  | malformed {q wire} (ne : wire ≠ []) (bad : field wire = none) : Scan c q wire none
  | rejected {q wire key v xs} (ok : field wire = some (key,v,xs))
      (bad : accept c q key v = none) : Scan c q wire none
  | next {q wire key v xs next result} (ok : field wire = some (key,v,xs))
      (pass : accept c q key v = some next) (tail : Scan c next xs result) :
      Scan c q wire result

def checked (c : Context) (result : Option Pending) : Option Pending :=
  result.bind fun p => if complete c p then some p else none

variable {c d : Context} {q q' : Pending} {wire y : Wire} {result : Option Pending}

theorem Scan.total (c : Context) (q : Pending) (wire : Wire) : ∃ result, Scan c q wire result := by
  by_cases empty : wire = []
  · subst wire;exact ⟨_,.empty⟩
  cases ok : field wire with
  | none => exact ⟨_,.malformed empty ok⟩
  | some f =>
    obtain ⟨key,v,xs⟩ := f
    cases pass : accept c q key v with
    | none => exact ⟨_,.rejected ok pass⟩
    | some next =>
      have lt : xs.length < wire.length := by have := field_bound ok;omega
      obtain ⟨out,h⟩ := Scan.total c next xs
      exact ⟨out,.next ok pass h⟩
termination_by wire.length

theorem Scan.reference (h : Scan c q wire result) :
    parse c (wire.length / 2) q wire = checked c result := by
  induction h with
  | empty => rw [parse];rfl
  | malformed ne bad => exact badField ne bad _ _ _
  | rejected ok bad => exact rejectedField ok bad
  | next ok pass _ ih => exact (acceptedField ok pass).trans ih

theorem Scan.paired (h : Scan c q wire result) (ctx : PublicContext c d)
    (pub : PublicWire c d wire y) (start : erase q = erase q') :
    ∃ result', Scan d q' y result' ∧ result.map erase = result'.map erase := by
  induction h generalizing q' y with
  | empty =>
    have nil : y = [] := List.length_eq_zero_iff.mp pub.size.symm
    subst y
    exact ⟨_,.empty,congrArg some start⟩
  | malformed ne bad =>
    have other : y ≠ [] := by
      intro nil
      exact ne (List.length_eq_zero_iff.mp (pub.size.trans (by rw [nil];rfl)))
    have missing : field y = none := by
      cases pub with
      | stop _ _ r => exact r
      | next _ l _ _ _ _ => rw [bad] at l;contradiction
    exact ⟨_,.malformed other missing,rfl⟩
  | @rejected q wire key v xs ok bad =>
    obtain ⟨w,ys,ok',sz,value,_⟩ := matchingValue pub ok
    have eq := erased_accept ctx start sz value
    rw [bad] at eq
    cases b : accept d q' key w with
    | none => exact ⟨_,.rejected ok' b,rfl⟩
    | some _ => simp [b] at eq
  | @next q wire key v xs next result ok pass _ ih =>
    obtain ⟨w,ys,ok',sz,value,tail⟩ := matchingValue pub ok
    have eq := erased_accept ctx start sz value
    rw [pass] at eq
    cases b : accept d q' key w with
    | none => simp [b] at eq
    | some next' =>
      simp only [b,Option.map_some,Option.some.injEq] at eq
      obtain ⟨out,scan,agree⟩ := ih tail eq
      exact ⟨out,.next ok' b scan,agree⟩

end Quic.TPRead.Registered
