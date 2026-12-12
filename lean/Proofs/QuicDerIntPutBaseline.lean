import Expected.QuicDerIntPutBaseline
import Proofs.QuicDerIntPutReference

namespace Quic.DerIntPut
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

theorem completed {profile : Profile} (m : Model profile)
    (status : Results m fun _ _ t => m.status t = 0)
    (output : Output m) (footprint : TraceFootprint m) (abi : Results m m.abi)
    (bounded : Bounded m)
    (exactTrace : TraceCorrect m)
    (internal : Interaction m) :
    Equal (requirements m) := by
  have loading : Quic.Put24.Contract.LoadPreserved profile := by
    intro load
    rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc,
      BitVec.add_comm load.slide _, ← BitVec.add_assoc, load.linkedTarget]
  have rollback : Results m fun _ s t => m.status t ≠ 0 → m.before t = m.before s :=
    fun l s t es h run failed => False.elim (failed (status l s t es h run))
  have independent : Independent m := by
    intro l s t l' s' t' es es' h h' eq run run'
    obtain ⟨_, word, bytes, _⟩ := output l s t es h run
    obtain ⟨_, word', bytes', _⟩ := output l' s' t' es' h' run'
    rw [← eq] at word' bytes'
    exact ⟨word.trans word'.symm, bytes.trans bytes'.symm⟩
  have traceEqual : PublicTrace m := by
    intro l s t l' s' t' trace trace' h h' eq run run'
    exact (exactTrace l s trace t h run).trans <| (congrArg (Quic.DerIntPut.trace profile) eq).trans <|
      (exactTrace l' s' trace' t' h' run').symm
  have timing : PublicTiming m := by
    intro charge l s t l' s' t' trace trace' h h' eq run run'
    rw [traceEqual l s t l' s' t' trace trace' h h' eq run run']
  have cap : Results m fun _ _ t => m.status t ≠ 1 := by
    intro l s t es entry runs
    rw [status l s t es entry runs]
    decide
  exact ⟨status, cap, output, independent, rollback, status,
    footprint, ⟨footprint, internal⟩, ⟨bounded, internal⟩, internal, internal,
    internal, internal, internal, ⟨loading, abi⟩, ⟨footprint, internal⟩,
    internal, bounded, ⟨bounded, internal⟩, output, ⟨exactTrace, traceEqual⟩, ⟨exactTrace, traceEqual⟩, timing,
    output, timing, internal, ⟨rollback, internal⟩, internal, internal⟩

theorem address_zero (a : Address) : address a 0 = a := by simp [address]

theorem address_next (a : Address) (i : Nat) :
    address a i + 1#64 = address a (i + 1) := by
  rw [address, address, BitVec.ofNat_add, BitVec.add_assoc]

theorem address_add (a : Address) (i j : Nat) :
    address (address a i) j = address a (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem address_nat {b : Address} {n i : Nat} (h : (region b n).Valid)
    (hi : i < n) : (address b i).toNat = b.toNat + i := by
  change b.toNat + n ≤ 2^64 at h
  rw [address, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem contains_address {b : Address} {n i : Nat} (h : (region b n).Valid)
    (hi : i < n) : (region b n).Contains (address b i) := by
  unfold Region.Contains
  rw [address_nat h hi]
  change b.toNat ≤ b.toNat + i ∧ b.toNat + i < b.toNat + n
  omega

theorem fits_address {b : Address} {n i w : Nat} (h : (region b n).Valid)
    (hi : i < n) (hw : i + w ≤ n) : Inside (region b n) (address b i) w := by
  unfold Inside
  rw [address_nat h hi]
  change b.toNat ≤ b.toNat + i ∧ b.toNat + i + w ≤ b.toNat + n
  omega

theorem contains_mono {b a : Address} {n m : Nat} (hn : n ≤ m) :
    (region b n).Contains a → (region b m).Contains a := by
  unfold Region.Contains region
  dsimp only

  omega

theorem contains_subregion {b a : Address} {n off size : Nat} (h : (region b n).Valid)
    (hi : off < n) (hsize : off + size ≤ n) :
    (region (address b off) size).Contains a → (region b n).Contains a := by
  unfold Region.Contains region
  dsimp only

  rw [address_nat h hi]
  omega

theorem length_slice (m : Address → BitVec 8) (a : Address) (n : Nat) :
    (slice m a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [slice, ih]

theorem slice_ext (m m' : Address → BitVec 8) (a : Address) (n : Nat)
    (h : ∀ i < n, m (address a i) = m' (address a i)) :
    slice m a n = slice m' a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (by omega)
    rw [address_zero] at h0
    simp only [slice, h0, List.cons.injEq, true_and]
    apply ih
    intro i hi
    have e : a + (1 : Address) = address a 1 := rfl

    rw [e, address_add, Nat.add_comm 1 i]
    exact h (i+1) (by omega)

theorem split_skipped {xs : List UInt8} (hx : xs ≠ []) :
    ∃ b bs, xs = List.replicate (skipped xs) 0 ++ b :: bs ∧
      b :: bs = xs.drop (skipped xs) ∧ (b ≠ 0 ∨ bs = []) := by
  induction xs with
  | nil => exact (hx rfl).elim
  | cons b rest ih =>
    cases rest with
    | nil => exact ⟨b, [], rfl, rfl, Or.inr rfl⟩
    | cons c cs =>
      by_cases h : b = 0
      · subst b
        obtain ⟨d, ds, h₁, h₂, h₃⟩ := ih (by simp)
        refine ⟨d, ds, ?_, ?_, h₃⟩
        · rw [skipped, if_pos rfl, Nat.add_comm 1, List.replicate_succ, List.cons_append]
          exact congrArg (List.cons 0) h₁
        · rw [skipped, if_pos rfl, Nat.add_comm 1, List.drop_succ_cons]
          exact h₂
      · exact ⟨b, c :: cs, by simp [skipped, h], by simp [skipped, h], Or.inl h⟩

theorem slice_take_drop (m : Address → BitVec 8) (a : Address) (n i : Nat) (h : i ≤ n) :
    (slice m a n).drop i = slice m (address a i) (n-i) := by
  induction i generalizing a n with
  | zero => simp [address_zero]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [slice, List.drop_succ_cons, ih (a + 1) n (by omega)]
      rw [show a + (1 : Address) = address a 1 from rfl, address_add, Nat.add_comm 1]
      congr 1
      omega

theorem slice_get (m : Address → BitVec 8) (a : Address) (n i : Nat) (h : i < n) :
    (slice m a n)[i]'(by rwa [length_slice]) = UInt8.ofBitVec (m (address a i)) := by
  induction i generalizing a n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [slice, address_zero]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [slice, List.getElem_cons_succ]
      rw [ih (a + 1) n (by omega)]
      rw [show a + (1 : Address) = address a 1 from rfl, address_add, Nat.add_comm 1]

theorem reference_split {xs : List UInt8} (hx : xs.length = 32) :
    let k := skipped xs
    let p := if padded xs then 1 else 0
    let kept := xs.drop k
    k < 32 ∧ kept.length = 32 - k ∧
    reference xs = [2, UInt8.ofNat (32-k+p)] ++ List.replicate p 0 ++ kept := by
  obtain ⟨b, bs, hsplit, hdrop, hstop⟩ := split_skipped (xs := xs) (by
    intro he; simp [he] at hx)
  have hlen : skipped xs + (bs.length + 1) = 32 := by
    conv at hx => lhs; rw [hsplit]
    simpa [List.length_replicate] using hx
  have hsrc : (List.replicate (skipped xs) 0 ++ b :: bs).length = 32 :=
    (congrArg List.length hsplit).symm.trans hx
  have he := reference_eq_kept (skipped xs) b bs hsrc hstop
  rw [← hsplit] at he
  have hp : padded xs = decide (128 ≤ b.toNat) := by simp [padded, ← hdrop]
  dsimp only
  rw [hp, ← hdrop, he]
  have hcount : 32 - skipped xs = bs.length + 1 := by omega
  simp only [encodeKept, hcount, List.length_cons]
  by_cases sign : 128 ≤ b.toNat <;> simp [sign] <;> omega

theorem scan_zero {xs : List UInt8} (i : Nat) (hi : i < skipped xs) :
    xs[i]?.getD 0 = 0 := by
  have hn : xs ≠ [] := by
    intro e
    simp [e, skipped] at hi
  obtain ⟨b, bs, hp, _, _⟩ := split_skipped hn
  have ht : (List.replicate (skipped xs) (0 : UInt8)).length > i := by simpa using hi
  rw [hp, List.getElem?_append_left ht]
  simp [hi]

theorem scan_stop {xs : List UInt8} (h : skipped xs + 1 < xs.length) :
    xs[skipped xs]?.getD 0 ≠ 0 := by
  have hn : xs ≠ [] := by
    intro e
    simp [e] at h
  obtain ⟨b, bs, hp, hd, hstop⟩ := split_skipped hn
  have hk := skipped xs
  have h₁ : xs[skipped xs]?.getD 0 = b := by
    have q := congrArg (fun l : List UInt8 => l.headD 0) hd
    have aux (l : List UInt8) : l.headD 0 = l[0]?.getD 0 := by cases l <;> rfl
    simpa [aux, List.getElem?_drop] using q.symm
  rw [h₁]
  rcases hstop with hb | hb
  · exact hb
  · exfalso
    have hlen := congrArg List.length hp
    simp [hb] at hlen
    omega

end Quic.DerIntPut
