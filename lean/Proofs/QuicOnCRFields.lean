import Proofs.QuicOnCRChoose

namespace Quic.OnCR
open Registered
open EthLib.Networking.Quic.Tls Wire
open Quic.HeapAlloc (Bytes)
open Quic.SigalgsOk (uint16 uint16_bound containsP256)

variable {b : Buffers} {r s : Bytes} {i z a v k n p d : Nat}

variable {xs : List UInt8}

theorem same_pair (agree : SameWire b r s)
    (first : PublicByte b r i) (second : PublicByte b r (i+1)) :
    pair s i = pair r i := by
  unfold pair octet
  rw [agree i first,agree (i+1) second]

theorem header_pairs (agree : SameWire b r s) (h : Header b r i)
    (fit : i+4 ≤ extEnd b r) (hi : extEnd b r ≤ b.stop) :
    two b.stop r s i (pair r i) ∧ two b.stop r s (i+2) (pair r (i+2)) := by
  have both : ∀ j, i ≤ j → j < i+4 → PublicByte b r j :=
    fun j lo up => ⟨by omega,.inr (.inr ⟨i,h,fit,lo,.inl up⟩)⟩
  exact ⟨⟨by omega,rfl,same_pair agree (both _ (by omega) (by omega)) (both _ (by omega) (by omega))⟩,
    ⟨by omega,rfl,same_pair agree (both _ (by omega) (by omega)) (both _ (by omega) (by omega))⟩⟩

theorem signature_slice (agree : SameWire b r s) (h : Header b r i)
    (fit : i+4+pair r (i+2) ≤ extEnd b r) (hi : extEnd b r ≤ b.stop)
    (x : Slice r (i+4) xs) (kind : pair r i = 13) (len : xs.length = pair r (i+2)) :
    Slice s (i+4) xs := by
  refine ⟨fun j hj => ?_⟩
  have pub : PublicByte b r (i+4+j) :=
    ⟨by omega,.inr (.inr ⟨i,h,by omega,by omega,.inr ⟨kind,fit,by omega⟩⟩)⟩
  rw [← agree _ pub, x.value]

theorem close_block (t c : Bool) (prior : List Extension) (hz : z ≤ 4080) :
    Walk b r s (.loop z z a (pending t c prior))
      (.publish (finish (pending t c prior))) 3 := by
  have check := Hop.loop (b := b) (r := r) (s := s) (a := a) (v := pending t c prior)
    (i := z) (z := z) (by omega) (by omega)
  rw [if_pos rfl] at check
  have final := check.thenHop (.complete (pending_le _ _ _))
  unfold finish
  by_cases mark : pending t c prior = 1
  · rw [if_neg (fun h => h mark)] at final
    rw [if_pos mark]
    exact final.thenHop .reject
  · rw [if_pos mark] at final
    rw [if_neg mark]
    exact final.bound (by decide)

theorem walk_extensions (t c : Bool) (agree : SameWire b r s)
    (hi : extEnd b r ≤ b.stop) (cap : b.stop ≤ 4080)
    (fuel : Nat) (prior : List Extension) (h : Header b r i)
    (hist : History b r s a i prior) (input : Slice r i xs)
    (endAt : i + xs.length = extEnd b r) (hf : xs.length ≤ fuel) :
    Walk b r s (.loop i (extEnd b r) a (pending t c prior))
      (.publish (remaining t c prior fuel xs)) (5000 * xs.length + 3) := by
  induction fuel generalizing i prior xs with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)
    subst xs
    simp only [List.length_nil,Nat.add_zero] at endAt
    rw [remaining_empty, endAt]
    exact close_block _ _ _ (by omega)
  | succ fuel ih =>
    by_cases empty : xs = []
    · subst xs
      simp only [List.length_nil,Nat.add_zero] at endAt
      rw [remaining_empty, endAt]
      exact close_block _ _ _ (by omega)
    have pos := List.length_pos_iff.mpr empty
    have check := Hop.loop (b := b) (r := r) (s := s) (a := a) (v := pending t c prior)
      (i := i) (z := extEnd b r) (by omega) (by omega)
    rw [if_neg (by omega)] at check
    have next := check.thenHop (.test (by omega) (by omega))
    by_cases short : xs.length < 4
    · rw [if_pos (by omega)] at next
      rw [remaining_short _ _ _ _ _ empty short]
      exact (next.thenHop .reject).bound (by omega)
    rw [if_neg (by omega)] at next
    obtain ⟨k,d⟩ := header_pairs agree h (by omega) hi
    have field := next.thenHop (.field (by omega) (by omega) k d)
    match xs with
    | [] | [_] | [_,_] | [_,_,_] => simp at short
    | u::w::hiByte::loByte::tail =>
      have kind := input.atPair
      have size : pair r (i+2) = uint16 hiByte loByte := input.tail.tail.atPair
      simp only [List.length_cons] at endAt hf ⊢
      rw [remaining_step]
      by_cases fits : uint16 hiByte loByte ≤ tail.length
      case neg =>
        rw [if_pos (by omega)] at field
        rw [if_neg fits]
        exact (field.thenHop .reject).bound (by omega)
      rw [if_neg (by omega)] at field
      rw [if_pos fits]
      let payload := tail.take (uint16 hiByte loByte)
      let e := ext u w payload
      have len : payload.length = pair r (i+2) := by simp [payload, size, fits]
      have ty : pair r i = e.kind.val := kind
      have ok : i+4+pair r (i+2) ≤ extEnd b r := by omega
      have part : Slice r (i+4) payload := input.tail.tail.tail.tail.take _
      have other := fun eq : e.kind.val = 13 =>
        signature_slice agree h ok hi part (ty.trans eq) len
      rw [ty] at field k
      have checked := check_field (v := pending t c prior) (z := extEnd b r)
        (n := i+4+pair r (i+2)) hist part other (by omega) (by omega) cap (pending_le _ _ _)
      have oneField := (field.append checked).thenHop .next
      change Walk _ _ _ _ (.loop _ _ _ (advance _ _ e)) _ at oneField
      rw [← pending_append t c prior e] at oneField
      have later := hist.snoc (e := e) k d
      have rest : Slice r (i+4+pair r (i+2)) (tail.drop (uint16 hiByte loByte)) := by
        rw [size]
        exact input.tail.tail.tail.tail.drop _
      have recRun := ih (prior ++ [e]) (.next h ok) later rest
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
      have := hist.ordered
      exact (oneField.append recRun).bound (by rw [List.length_drop]; omega)

end Quic.OnCR
