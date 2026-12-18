import Proofs.QuicCertExtsHeader

namespace Quic.CertExts
open EthLib.Serialization.Der

def next (input : ByteArray) (p : Nat) : Option Header :=
  (Quic.DerNext.reference (input.extract p input.size)).map fun r =>
    ⟨r.tag,p,p+r.start,p+r.stop⟩

theorem next_eq (i : ByteArray) (p : Nat) (lim : i.size ≤ 2048) :
    next i p = (headerAt i p i.size).toOption := by
  rw [header_shift]
  unfold next Quic.DerNext.reference
  cases eq : headerAt (i.extract p i.size) 0 (i.extract p i.size).size with
  | error => rfl
  | ok h =>
    obtain ⟨off,_,_,stop⟩ := bounds eq
    rw [ByteArray.size_extract] at stop
    dsimp only
    rw [if_pos (by omega)]
    simp [Except.toOption,Except.map,shift,off]

theorem next_bounds {i : ByteArray} {p : Nat} {h : Header}
    (lim : i.size ≤ 2048) (eq : next i p = some h) :
    h.offset = p ∧ p + 2 ≤ h.start ∧ h.start ≤ h.stop ∧ h.stop ≤ i.size := by
  rw [next_eq _ _ lim] at eq
  cases e : headerAt i p i.size with
  | error => rw [e] at eq; contradiction
  | ok x =>
    rw [e] at eq
    cases eq
    exact bounds e

def siblings (i : ByteArray) (p : Nat) : Option (List Value) :=
  ((headers i p i.size).toOption).map fun hs => hs.map (·.value i)

private theorem suffix_eq (i : ByteArray) (n m p : Nat) (acc : List Header)
    (hn : i.size - p ≤ n) (hm : i.size - p ≤ m) :
    (headers.go i i.size n p acc).toOption =
      (headers.go i i.size m p []).toOption.map (acc.reverse ++ ·) := by
  cases n with
  | zero =>
    have done : i.size ≤ p := by omega
    cases m <;> simp [headers.go,done,Except.toOption]
  | succ n =>
    by_cases done : i.size ≤ p
    · cases m <;> simp [headers.go,done,Except.toOption]
    cases m with
    | zero => omega
    | succ m =>
      rw [headers.go,headers.go,if_neg done,if_neg done]
      cases e : headerAt i p i.size with
      | error => rfl
      | ok h =>
        have step := bounds e
        have left := suffix_eq i n m h.stop (h :: acc) (by omega) (by omega)
        have reflacc : (headers.go i i.size m h.stop [h]).toOption =
            (headers.go i i.size m h.stop []).toOption.map ([h] ++ ·) := by
          exact suffix_eq i m m h.stop [h] (by omega) (by omega)
        rw [left, reflacc]
        simp [Function.comp_def]
termination_by i.size - p
decreasing_by all_goals omega

theorem siblings_end (i : ByteArray) : siblings i i.size = some [] := by
  simp [siblings,headers,headers.go,Except.toOption]

theorem siblings_step (i : ByteArray) (p : Nat) (lim : i.size ≤ 2048) (lt : p < i.size) :
    siblings i p = (next i p).bind fun h =>
      (siblings i h.stop).map (h.value i :: ·) := by
  rw [next_eq _ _ lim]
  unfold siblings headers
  obtain ⟨n,fuel⟩ : ∃ n, i.size - p = n+1 := ⟨i.size - p - 1, by omega⟩
  rw [fuel,headers.go,if_neg (by omega)]
  cases e : headerAt i p i.size with
  | error => rfl
  | ok h =>
    have step := bounds e
    rw [suffix_eq i n (i.size - h.stop) h.stop [h] (by omega) (by omega)]
    simp [Except.toOption,Function.comp_def]


end Quic.CertExts
