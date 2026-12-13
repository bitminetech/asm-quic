import Expected.QuicCrxCompactBaseline

namespace Quic.CrxCompact

open Quic.Baseline Quic.Reference.CrxCompact

theorem statusCases (s : State) :
    status s = 2 ∨ status s = 1 ∨ status s = 0 := by
  unfold status
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem noCapacityFailure (s : State) (h : endOf s.ranges ≤ capacity) :
    status s ≠ 1 := by
  unfold status
  split <;> simp_all

/-- The final range end and first-range guard are established before TLS consumption. -/
theorem validCallerStatus (s : State)
    (count : s.ranges.length ≤ 4)
    (nonempty : s.ranges.all (fun r => r.start < r.stop) = true)
    (separatedRanges : separated s.ranges = true)
    (first : s.taken = 0 ∨ ∃ r, s.ranges.head? = some r ∧ r.start = 0 ∧ s.taken ≤ r.stop)
    (absoluteEnd : s.base + endOf s.ranges ≤ maxCryptoOffset)
    (withinRoom : endOf s.ranges ≤ capacity) : status s = 0 := by
  have pref : contiguousPrefix s = true := by
    rcases first with zero | ⟨r, head, start, stop⟩
    · simp [contiguousPrefix, zero]
    · simp [contiguousPrefix, head, start, stop]
  simp [status, valid, count, nonempty, separatedRanges, pref, absoluteEnd,
    Nat.not_lt.mpr withinRoom]

/-- All three bodies check unsigned wrap and the top two bits of the sum. -/
theorem absoluteEndCheck (base last : Word) :
    (base.toNat ≤ (base + last).toNat ∧ (base + last) >>> 62 = 0) ↔
      base.toNat + last.toNat ≤ maxCryptoOffset := by
  have hb := base.isLt
  have he := last.isLt
  have combined : (base + last).toNat = (base.toNat + last.toNat) % (2^64) :=
    BitVec.toNat_add _ _
  have top : (base + last) >>> 62 = 0 ↔ (base + last).toNat < 2^62 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight]
    rw [Nat.shiftRight_eq_div_pow]
    change (base + last).toNat / 2^62 = 0 ↔ _
    omega
  rw [top, combined]
  unfold maxCryptoOffset
  by_cases below : base.toNat + last.toNat < 2^64
  · rw [Nat.mod_eq_of_lt below]
    omega
  · have modValue : (base.toNat + last.toNat) % 2^64 = base.toNat + last.toNat - 2^64 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [modValue]
    omega

theorem invalidRollback (s : State) (h : status s ≠ 0) : compact s = (status s, s) := by
  simp [compact, h]

theorem untakenRollback (s : State) (h : s.taken = 0) : compact s = (status s, s) := by
  simp [compact, h]

theorem movedBound (m : Bytes) (k : Public) : moved m k ≤ capacity - 1 := by
  unfold moved
  dsimp only
  split
  · rename_i good
    have h := good.1
    unfold status at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · rename_i cap
        have room := Nat.le_of_not_gt cap
        have consumed := Nat.zero_lt_of_ne_zero good.2
        omega
  · simp

theorem absoluteEndpoint (base start taken : Nat) (h : taken ≤ start) :
    base + taken + (start - taken) = base + start := by omega

theorem validPrefixEnd (s : State) (h : status s = 0) :
    s.taken = 0 ∨ ∃ first ∈ s.ranges, first.start = 0 ∧ s.taken ≤ first.stop := by
  have hv : valid s = true := by
    unfold status at h
    by_cases a : valid s
    · exact a
    · simp [a] at h
  have hpre : contiguousPrefix s = true := by
    unfold valid at hv
    simp only [Bool.and_eq_true] at hv
    exact hv.1.2
  by_cases taken : s.taken = 0
  · exact .inl taken
  · right
    unfold contiguousPrefix at hpre
    cases ranges : s.ranges with
    | nil => simp [ranges, taken] at hpre
    | cons first rest =>
      refine ⟨first, by simp, ?_⟩
      simpa [ranges, taken] using hpre

private theorem laterRanges {taken : Nat} {first : Range} {rest : List Range}
    (before : taken ≤ first.stop)
    (gaps : separated (first :: rest) = true)
    (widths : rest.all (fun r => r.start < r.stop) = true) :
    ∀ r ∈ rest, taken ≤ r.start ∧ r.start < r.stop := by
  induction rest generalizing first with
  | nil => simp
  | cons second tail ih =>
    simp only [separated, Bool.and_eq_true, decide_eq_true_eq, List.all_cons] at gaps widths
    intro r mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨by omega, widths.1⟩
    · exact ih (by omega) gaps.2 widths.2 r mem

/-- A successful nonempty compaction can retire only the first interval. -/
theorem compactRanges {s : State} {first : Range} {rest : List Range}
    (ranges : s.ranges = first :: rest) (success : status s = 0) (consumed : s.taken ≠ 0) :
    (compact s).2.ranges =
      if s.taken = first.stop then rest.map (shifted s.taken)
      else shifted s.taken first :: rest.map (shifted s.taken) := by
  have good : valid s = true := by
    cases h : valid s
    · simp [status, h] at success
    · rfl
  have pref : contiguousPrefix s = true := by
    unfold valid at good
    simp only [Bool.and_eq_true] at good
    exact good.1.2
  have firstFacts : first.start = 0 ∧ s.taken ≤ first.stop := by
    simpa [contiguousPrefix, consumed, ranges] using pref
  have tailFacts : ∀ r ∈ rest, s.taken ≤ r.start ∧ r.start < r.stop := by
    unfold valid at good
    simp only [Bool.and_eq_true, ranges, List.all_cons] at good
    exact laterRanges firstFacts.2 good.1.1.2 good.1.1.1.2.2
  have tailSurvives :
      (rest.map (shifted s.taken)).filter (fun r => r.start < r.stop) =
        rest.map (shifted s.taken) := by
    apply List.filter_eq_self.mpr
    intro r mem
    obtain ⟨a, present, eq⟩ := List.mem_map.mp mem
    subst r
    have facts := tailFacts a present
    simp only [shifted, decide_eq_true_eq]
    omega
  have noEarlyExit : (status s ≠ 0 || s.taken == 0) = false := by simp [success, consumed]
  simp only [compact, noEarlyExit, Bool.false_eq_true, if_false, ranges, List.map_cons,
    List.filter_cons, tailSurvives]
  have firstSurvives : (shifted s.taken first).start < (shifted s.taken first).stop ↔
      s.taken ≠ first.stop := by
    simp only [shifted, firstFacts.1, Nat.zero_sub]
    omega
  simp only [decide_eq_true_eq, firstSurvives, ne_eq]
  by_cases exhausted : s.taken = first.stop <;> simp [exhausted]

/-- An overlapping forward byte loop, indexed by the number of bytes written. -/
def forward {α : Type} (taken : Nat) (before : Nat → α) : Nat → Nat → α
  | 0 => before
  | i + 1 =>
    let m := forward taken before i
    fun a => if a = i then m (i + taken) else m a

theorem forwardResult {α : Type} (taken : Nat) (before : Nat → α) (i a : Nat) :
    forward taken before i a = if a < i then before (a + taken) else before a := by
  induction i generalizing a with
  | zero => simp [forward]
  | succ i ih =>
    unfold forward
    by_cases atCursor : a = i
    · subst a
      simp only [if_pos rfl, Nat.lt_succ_self]
      rw [ih]
      have outside := Nat.not_lt_of_ge (Nat.le_add_right i taken)
      simp [outside]
    · have lower : a < i + 1 ↔ a < i := by omega
      simp [atCursor, lower, ih]

theorem chainAppend {S : Type} {step : S → Observation → S → Prop}
    {s t u : S} {a b : List Observation} (first : Chain step s a t)
    (second : Chain step t b u) : Chain step s (a ++ b) u := by
  induction first with
  | nil => exact second
  | next h _ ih => exact .next h (ih second)

def Determinate {S : Type} (step : S → Observation → S → Prop) : Prop :=
  ∀ {s a b t u}, step s a t → step s b u → a = b ∧ t = u

theorem chainPrefix {S : Type} {step : S → Observation → S → Prop} (det : Determinate step)
    {s t u : S} {a b : List Observation} (pre : Chain step s a t) (whole : Chain step s b u)
    (halt : ∀ o v, ¬ step u o v) :
    ∃ tail, b = a ++ tail ∧ Chain step t tail u := by
  induction pre generalizing b u with
  | nil => exact ⟨b, rfl, whole⟩
  | next head rest ih =>
    cases whole with
    | nil => exact False.elim (halt _ _ head)
    | next head' rest' =>
      obtain ⟨rfl, rfl⟩ := det head head'
      obtain ⟨tail, eq, tailRun⟩ := ih rest' halt
      exact ⟨tail, by simp [eq], tailRun⟩

theorem completedUnique {S : Type} {step : S → Observation → S → Prop} (det : Determinate step)
    {s t u : S} {a b : List Observation} (first : Chain step s a t) (second : Chain step s b u)
    (haltFirst : ∀ o v, ¬ step t o v) (haltSecond : ∀ o v, ¬ step u o v) :
    a = b ∧ t = u := by
  obtain ⟨tail, eq, remaining⟩ := chainPrefix (step := step) det first second haltSecond
  cases remaining with
  | nil => exact ⟨by simpa using eq.symm, rfl⟩
  | next head _ => exact False.elim (haltFirst _ _ head)

end Quic.CrxCompact
