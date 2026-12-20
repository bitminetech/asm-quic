import Reference.QuicOnEE
import Proofs.QuicTPRead

namespace Quic.OnEE
open TPRead (Wire Context State)
open EthLib.Base.ByteOrder

theorem word_read {wire rest : Wire} {n : Nat} (h : word wire = some (n,rest)) :
    ∃ a b, wire = a :: b :: rest ∧ Rd16.reference 2 a b = some n ∧ n < 65536 := by
  match wire with
  | [] | [_] => contradiction
  | a :: b :: xs =>
    simp [word, Rd16.reference] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨a,b,rfl,rfl,by simpa using ofBE_lt [a,b]⟩

theorem extension_span {wire rest value : Wire} {tag : Nat}
    (h : extension wire = some (tag,value,rest)) :
    ∃ a b c d, wire = a :: b :: c :: d :: (value ++ rest) ∧
      Rd16.reference 2 a b = some tag ∧ Rd16.reference 2 c d = some value.length := by
  unfold extension at h
  cases first : word wire with
  | none => simp [first] at h
  | some x =>
    obtain ⟨t,xs⟩ := x
    obtain ⟨a,b,rfl,ht,_⟩ := word_read first
    cases second : word xs with
    | none => simp [first,second] at h
    | some y =>
      obtain ⟨n,body⟩ := y
      obtain ⟨c,d,rfl,hn,_⟩ := word_read second
      simp [first,second,guard] at h
      split at h
      · simp at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact ⟨a,b,c,d,by simp,ht,by
          rw [List.length_take,Nat.min_eq_left (by assumption)]
          exact hn⟩
      · contradiction

theorem extension_size {wire rest value : Wire} {tag : Nat}
    (h : extension wire = some (tag,value,rest)) :
    wire.length = 4 + value.length + rest.length := by
  obtain ⟨_,_,_,_,rfl,_⟩ := extension_span h
  simp only [List.length_cons,List.length_append]
  omega

theorem enough (wire : Wire) (p : Pending) (n m : Nat)
    (hn : wire.length / 4 ≤ n) (hm : wire.length / 4 ≤ m) :
    scan n p wire = scan m p wire := by
  induction n generalizing wire p m with
  | zero =>
    cases wire with
    | nil => cases m <;> rfl
    | cons b bs =>
      cases m with
      | zero => rfl
      | succ m =>
        cases e : extension (b :: bs) with
        | none => simp [scan,e]
        | some x =>
          obtain ⟨tag,v,rest⟩ := x
          have := extension_size e
          omega
  | succ n ih =>
    cases wire with
    | nil => cases m <;> rfl
    | cons b bs =>
      cases e : extension (b :: bs) with
      | none => cases m <;> simp [scan,e]
      | some x =>
        obtain ⟨tag,v,rest⟩ := x
        have := extension_size e
        cases m with
        | zero => omega
        | succ m =>
          cases a : accept p tag v with
          | error => simp [scan,e,a]
          | ok q => simpa [scan,e,a] using ih rest q m (by omega) (by omega)

theorem rollback (c : Context) (s : State) (wire : Wire)
    (h : (reference c s wire).1 ≠ 0) : (reference c s wire).2 = s := by
  unfold reference at *
  split
  · rfl
  · rename_i data e
    rw [e] at h
    exact congrArg Prod.snd (TPRead.rollback c s data h)

end Quic.OnEE
