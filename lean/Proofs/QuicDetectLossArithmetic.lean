import Proofs.QuicDetectLossReference

namespace Quic.DetectLoss

abbrev Word := BitVec 64

def unset : Word := -1

def wordMaximum (a b : Word) : Word :=
  if b.toNat < a.toNat then a else b

def wordDelay (latest smooth : Word) : Word :=
  let rtt := wordMaximum latest smooth
  let scaled := rtt + (rtt >>> 3)
  if scaled.toNat < rtt.toNat then unset
  else wordMaximum scaled 1000

/-- Produces the sentinel whenever no finite send time can satisfy the age test. -/
def wordCutoff (now delay : Word) : Word :=
  if delay.toNat ≤ now.toNat then now - delay else unset

def wordLost (now latest smooth largest number sent : Word) : Bool :=
  let cutoff := wordCutoff now (wordDelay latest smooth)
  decide (3 ≤ (largest - number).toNat ∨ (cutoff ≠ unset ∧ sent.toNat ≤ cutoff.toNat))

def wordPending (sent delay : Word) : Word :=
  let sum := sent + delay
  if sum.toNat < sent.toNat then unset else sum

theorem unset_nat : unset.toNat = timerNone := by decide

private theorem maximum_nat (a b : Word) :
    (wordMaximum a b).toNat = max a.toNat b.toNat := by
  unfold wordMaximum
  split <;> omega

theorem wrapped (a b : Word) :
    (a + b).toNat < a.toNat ↔ 2^64 ≤ a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_add]
  by_cases h : a.toNat + b.toNat < 2^64
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2^64 ≤ a.toNat + b.toNat),
        Nat.mod_eq_of_lt (by omega : a.toNat + b.toNat - 2^64 < 2^64)]
    omega

theorem word_delay_projection (latest smooth : Word) :
    (wordDelay latest smooth).toNat = min (lossDelay latest.toNat smooth.toNat) timerNone := by
  let rtt := wordMaximum latest smooth
  have hm : rtt.toNat = max latest.toNat smooth.toNat := maximum_nat _ _
  have hs : (rtt >>> 3).toNat = rtt.toNat / 8 := by
    simp [Nat.shiftRight_eq_div_pow]
  have hd : lossDelay latest.toNat smooth.toNat = max 1000 (rtt.toNat + rtt.toNat / 8) := by
    simp only [lossDelay, kGranularity, ← hm, delay_split]
  unfold wordDelay
  rw [hd]
  change (if (rtt + (rtt >>> 3)).toNat < rtt.toNat then unset
    else wordMaximum (rtt + (rtt >>> 3)) 1000).toNat = _
  split
  · rename_i over
    have overflow := (wrapped rtt (rtt >>> 3)).mp over
    rw [hs] at overflow
    rw [unset_nat]
    unfold timerNone
    omega
  · rename_i finite
    have fits := mt (wrapped rtt (rtt >>> 3)).mpr finite
    rw [hs] at fits
    have h : rtt.toNat + rtt.toNat / 8 < 2^64 := by omega
    rw [maximum_nat, BitVec.toNat_add, hs, Nat.mod_eq_of_lt h]
    change max (rtt.toNat + rtt.toNat / 8) 1000 =
      min (max 1000 (rtt.toNat + rtt.toNat / 8)) timerNone
    unfold timerNone
    omega

private theorem sub_fits (a b : Word) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  have ha := a.isLt
  rw [BitVec.toNat_sub]
  rw [show 2^64 - b.toNat + a.toNat = 2^64 + (a.toNat - b.toNat) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : a.toNat - b.toNat < 2^64)]

theorem word_age_correct (now latest smooth sent : Word) (finiteNow : now.toNat < timerNone) :
    let cutoff := wordCutoff now (wordDelay latest smooth)
    (cutoff ≠ unset ∧ sent.toNat ≤ cutoff.toNat) ↔
      sent.toNat + lossDelay latest.toNat smooth.toNat ≤ now.toNat := by
  let delay := wordDelay latest smooth
  have hp := word_delay_projection latest smooth
  change delay.toNat = _ at hp
  change (wordCutoff now delay ≠ unset ∧ sent.toNat ≤ (wordCutoff now delay).toNat) ↔ _
  unfold wordCutoff
  split
  · rename_i enough
    have exactDelay : delay.toNat = lossDelay latest.toNat smooth.toNat := by omega
    have exactSub := sub_fits now delay enough
    have nonsentinel : now - delay ≠ unset := by
      intro eq
      have h := congrArg BitVec.toNat eq
      rw [exactSub, unset_nat] at h
      omega
    constructor
    · intro h
      have le := h.2
      rw [exactSub, exactDelay] at le
      omega
    · intro h
      refine ⟨nonsentinel, ?_⟩
      rw [exactSub, exactDelay]
      omega
  · rename_i tooYoung
    simp only [ne_eq, not_true_eq_false, false_and, false_iff]
    omega

theorem word_lost_correct (now latest smooth largest number sent : Word)
    (finiteNow : now.toNat < timerNone) (eligibleNumber : number.toNat ≤ largest.toNat) :
    wordLost now latest smooth largest number sent =
      isLost now.toNat (lossDelay latest.toNat smooth.toNat) largest.toNat
        ⟨0, number.toNat, sent.toNat, false, false⟩ := by
  have age := word_age_correct now latest smooth sent finiteNow
  have gap := packet_gap largest.toNat number.toNat eligibleNumber
  dsimp only at age
  simp only [wordLost, isLost, kPacketThreshold]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, sub_fits largest number eligibleNumber, ← gap, age]
  exact or_comm

instance (now latest smooth largest : Nat) (p : Packet) :
    Decidable (ThresholdLoss now latest smooth largest p) := by
  unfold ThresholdLoss
  infer_instance

theorem word_classifier_threshold (now latest smooth largest number sent : Word)
    (finiteNow : now.toNat < timerNone) :
    let cutoff := wordCutoff now (wordDelay latest smooth)
    (number.toNat + 3 ≤ largest.toNat ∨ cutoff ≠ unset ∧ sent.toNat ≤ cutoff.toNat) ↔
      ThresholdLoss now.toNat latest.toNat smooth.toNat largest.toNat
        ⟨0, number.toNat, sent.toNat, false, false⟩ := by
  have age := word_age_correct now latest smooth sent finiteNow
  dsimp only at age
  change _ ↔ (sent.toNat + lossDelay latest.toNat smooth.toNat ≤ now.toNat) ∨
    (number.toNat + 3 ≤ largest.toNat)
  rw [← age]
  exact or_comm

theorem word_pending_projection (latest smooth sent : Word) :
    (wordPending sent (wordDelay latest smooth)).toNat =
      encodeLossTime (some (sent.toNat + lossDelay latest.toNat smooth.toNat)) := by
  let delay := wordDelay latest smooth
  have hp : delay.toNat = min (lossDelay latest.toNat smooth.toNat) timerNone :=
    word_delay_projection latest smooth
  change (wordPending sent delay).toNat = _
  change (if (sent + delay).toNat < sent.toNat then unset else sent + delay).toNat =
    min (sent.toNat + lossDelay latest.toNat smooth.toNat) timerNone
  split
  · rename_i over
    have overflow := (wrapped sent delay).mp over
    rw [unset_nat]
    unfold timerNone at *
    omega
  · rename_i finite
    have fits := mt (wrapped sent delay).mpr finite
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
    unfold timerNone at *
    have hi := sent.isLt
    have hd := delay.isLt
    omega

private theorem minimum_nat (a b : Word) :
    (if a.toNat < b.toNat then a else b).toNat = min a.toNat b.toNat := by
  split <;> omega

/-- On every eligible pending packet the detector keeps the smallest finite
candidate, using the NONE word for every deadline outside the timer domain. -/
def retainDeadline (latest smooth : Word) (timer : Word) (sent : Word) : Word :=
  let candidate := wordPending sent (wordDelay latest smooth)
  if candidate.toNat < timer.toNat then candidate else timer

private theorem encodeMinimum (timer : Option Nat) (deadline : Nat) :
    encodeLossTime (earliest timer deadline) =
      min (encodeLossTime (some deadline)) (encodeLossTime timer) := by
  cases timer with
  | none =>
    simp only [earliest, encodeLossTime]
    omega
  | some t =>
    simp only [earliest, encodeLossTime]
    omega

theorem retainDeadline_correct (latest smooth timer sent : Word) (deadline : Option Nat)
    (related : timer.toNat = encodeLossTime deadline) :
    (retainDeadline latest smooth timer sent).toNat =
      encodeLossTime (earliest deadline (sent.toNat + lossDelay latest.toNat smooth.toNat)) := by
  unfold retainDeadline
  rw [minimum_nat, word_pending_projection, related, encodeMinimum]

/-- The running word-sized loss timer agrees with projection of A.10's
mathematical pending minimum at every prefix. -/
theorem retainDeadlineFold_correct (latest smooth : Word) (pendingTimes : List Word)
    (timer : Word) (deadline : Option Nat)
    (related : timer.toNat = encodeLossTime deadline) :
    (pendingTimes.foldl (retainDeadline latest smooth) timer).toNat =
      encodeLossTime (pendingTimes.foldl (fun acc sent =>
        earliest acc (sent.toNat + lossDelay latest.toNat smooth.toNat)) deadline) := by
  induction pendingTimes generalizing timer deadline with
  | nil => exact related
  | cons sent pending ih =>
    simp only [List.foldl_cons]
    exact ih _ _ (retainDeadline_correct latest smooth timer sent deadline related)

structure LiveWords where
  space : Word
  number : Word
  sent : Word
  flight : Bool
  eliciting : Bool

def LiveWords.packet (p : LiveWords) : Packet :=
  ⟨p.space.toNat, p.number.toNat, p.sent.toNat, p.flight, p.eliciting⟩

private def liveEligible (space largest : Word) (p : LiveWords) : Bool :=
  p.space == space && decide (p.number.toNat ≤ largest.toNat)

private def nativeLoss (now latest smooth largest : Word) (p : LiveWords) : Bool :=
  wordLost now latest smooth largest p.number p.sent

private def scanLiveRecord (space now latest smooth largest : Word)
    (state : List Packet × Word) (p : LiveWords) : List Packet × Word :=
  if liveEligible space largest p then
    if nativeLoss now latest smooth largest p then (state.1 ++ [p.packet], state.2)
    else (state.1, retainDeadline latest smooth state.2 p.sent)
  else state

/-- The detector visits eligible live packets in a single pass and keeps the
running lost list and pending minimum. -/
def runLiveScan (space now latest smooth largest : Word) (live : List LiveWords) :
    List Packet × Word :=
  live.foldl (scanLiveRecord space now latest smooth largest) ([], unset)

private theorem scanLiveFold (space now latest smooth largest : Word)
    (live : List LiveWords) (lostSoFar : List Packet) (timer : Word) :
    let selected := live.filter (liveEligible space largest)
    let lost := selected.filter (nativeLoss now latest smooth largest)
    let pending := selected.filter (fun p => !(nativeLoss now latest smooth largest p))
    live.foldl (scanLiveRecord space now latest smooth largest) (lostSoFar, timer) =
      (lostSoFar ++ lost.map LiveWords.packet,
        (pending.map LiveWords.sent).foldl (retainDeadline latest smooth) timer) := by
  induction live generalizing lostSoFar timer with
  | nil => simp
  | cons packet rest ih =>
    dsimp only
    cases eligible : liveEligible space largest packet
    · simp only [List.foldl_cons, scanLiveRecord, List.filter_cons, eligible, Bool.false_eq_true, if_false]
      exact ih _ _
    · cases taken : nativeLoss now latest smooth largest packet
      · simp only [List.foldl_cons, scanLiveRecord, List.filter_cons, eligible, if_true,
          taken, Bool.false_eq_true, if_false, Bool.not_false, List.map_cons]
        exact ih _ _
      · simp only [List.foldl_cons, scanLiveRecord, List.filter_cons, eligible, if_true,
          taken, Bool.not_true, Bool.false_eq_true, if_false, List.map_cons]
        rw [ih, List.append_assoc]
        rfl

theorem liveScan_correct (space now latest smooth largest : Word) (live : List LiveWords)
    (finiteNow : now.toNat < timerNone) :
    let actual := runLiveScan space now latest smooth largest live
    let expected := detectAndRemove space.toNat now.toNat latest.toNat smooth.toNat
      (some largest.toNat) (live.map LiveWords.packet)
    actual.1 = expected.lost ∧ actual.2.toNat = encodeLossTime expected.lossTime := by
  let selected := live.filter (liveEligible space largest)
  let delay := lossDelay latest.toNat smooth.toNat
  have eligibleEq : ∀ p : LiveWords, liveEligible space largest p =
      eligible space.toNat largest.toNat p.packet := by
    intro p
    simp only [liveEligible, eligible, LiveWords.packet]
    by_cases h : p.space = space
    · simp [h]
    · have diff : p.space.toNat ≠ space.toNat := fun eq => h (BitVec.eq_of_toNat_eq eq)
      rw [show (p.space == space) = false from beq_eq_false_iff_ne.mpr h,
        show (p.space.toNat == space.toNat) = false from beq_eq_false_iff_ne.mpr diff]
      rfl
  have filterEq : selected.map LiveWords.packet =
      (live.map LiveWords.packet).filter (eligible space.toNat largest.toNat) := by
    rw [List.filter_map]
    exact congrArg (List.map LiveWords.packet) (List.filter_congr (fun p _ => eligibleEq p))
  have classified (p : LiveWords) (mem : p ∈ selected) :
      nativeLoss now latest smooth largest p = isLost now.toNat delay largest.toNat p.packet := by
    have small : p.number.toNat ≤ largest.toNat := by
      have yes := (List.mem_filter.1 mem).2
      exact of_decide_eq_true (Bool.and_eq_true_iff.1 yes).2
    exact word_lost_correct now latest smooth largest p.number p.sent finiteNow small
  unfold runLiveScan detectAndRemove
  dsimp only
  rw [scanLiveFold, ← filterEq, List.filter_map, List.filter_map]
  have lossSelection : selected.filter (nativeLoss now latest smooth largest) =
      selected.filter (isLost now.toNat delay largest.toNat ∘ LiveWords.packet) := by
    exact List.filter_congr (fun p mem => classified p mem)
  have pendingSelection : selected.filter (fun p => !(nativeLoss now latest smooth largest p)) =
      selected.filter ((fun p => !(isLost now.toNat delay largest.toNat p)) ∘ LiveWords.packet) := by
    exact List.filter_congr (fun p mem => congrArg Bool.not (classified p mem))
  constructor
  · rw [List.nil_append, lossSelection]
  · rw [pendingSelection]
    simp only [List.foldl_map]
    simpa only [List.foldl_map, LiveWords.packet] using
      retainDeadlineFold_correct latest smooth
        ((selected.filter ((fun p => !(isLost now.toNat delay largest.toNat p)) ∘ LiveWords.packet)).map LiveWords.sent)
        unset none unset_nat

end Quic.DetectLoss
