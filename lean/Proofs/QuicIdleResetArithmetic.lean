import Expected.QuicIdleResetArithmetic

namespace Quic.IdleReset

private theorem disabledNat : disabled.toNat = wordMax := by decide
private theorem maxMs : maxMilliseconds = 18446744073709551 := by decide

theorem checkedAdd_spec (a b : Word) :
    checkedAdd a b =
      if a.toNat + b.toNat < 2^64 then some (a + b) else none := by
  simp only [checkedAdd]
  rw [BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  split <;> split <;> first | rfl | omega

private theorem addNat (a b : Word) (fits : a.toNat + b.toNat < 2^64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt fits]

private theorem microsExact (ms : Word) (h : ms.toNat ≤ maxMilliseconds) :
    (ms * 1000).toNat = micros ms := by
  rw [BitVec.toNat_mul]
  have fit : ms.toNat * 1000 < 2^64 := by rw [maxMs] at h; omega
  change (ms.toNat * 1000) % 2^64 = ms.toNat * 1000
  exact Nat.mod_eq_of_lt fit

private theorem microsOverflow (ms : Word) (h : maxMilliseconds < ms.toNat) :
    2^64 ≤ micros ms := by
  rw [maxMs] at h
  unfold micros
  omega

private theorem narrowMicros (ms : Word) :
    (saturatedMicros ms).toNat = min wordMax (micros ms) := by
  unfold saturatedMicros
  split
  next h =>
    have bound := microsOverflow ms h
    rw [disabledNat, Nat.min_eq_left (by unfold wordMax; omega)]
  next h =>
    have narrow := microsExact ms (by omega)
    have bound := (ms * 1000).isLt
    rw [narrow, Nat.min_eq_right (by unfold wordMax; omega)]

private theorem wordZero (a : Word) : a.toNat = 0 ↔ a = 0 := by
  constructor
  · intro h
    exact BitVec.eq_of_toNat_eq h
  · intro h
    subst a
    rfl

private theorem smallerNat (a b : Word) :
    (smallerNonzero a b).toNat =
      if a.toNat = 0 then b.toNat else if b.toNat = 0 then a.toNat else min a.toNat b.toNat := by
  simp only [smallerNonzero, wordZero]
  by_cases ha : a = 0
  · simp only [if_pos ha]
  · by_cases hb : b = 0
    · simp only [if_neg ha, if_pos hb, if_pos (Or.inl hb : b = 0 ∨ a.toNat < b.toNat)]
    · simp only [if_neg ha, if_neg hb]
      by_cases le : a.toNat < b.toNat
      · rw [if_pos (Or.inr le : b = 0 ∨ a.toNat < b.toNat), Nat.min_eq_left (by omega)]
      · rw [if_neg (fun h => h.elim hb le), Nat.min_eq_right (by omega)]

private theorem narrowIdle (localUs peerMs : Word) :
    (idleWait localUs peerMs).toNat = min wordMax (effectiveIdle localUs peerMs) := by
  have peerZero : min wordMax (micros peerMs) = 0 ↔ peerMs = 0 := by
    have hz : wordMax ≠ 0 := by decide
    simp only [Nat.min_eq_zero_iff, hz, false_or, micros]
    rw [← wordZero peerMs]
    omega
  have localFit : localUs.toNat ≤ wordMax := by
    have := localUs.isLt
    unfold wordMax
    omega
  simp only [idleWait, smallerNat, narrowMicros, peerZero, wordZero, effectiveIdle]
  by_cases ha : localUs = 0
  · simp only [if_pos ha]
  · by_cases hb : peerMs = 0
    · simp only [if_neg ha, if_pos hb, Nat.min_eq_right localFit]
    · simp only [if_neg ha, if_neg hb, Nat.min_left_comm]

private theorem deadlineCongruent (now : Word) (a b : Nat) :
    deadline now (max (min wordMax a) b) = deadline now (max a b) := by
  unfold deadline
  congr 1
  unfold wordMax lastFinite
  omega

private theorem reserveAdd (a b : Word) :
    reserveDisabled (checkedAdd a b) = deadline b a.toNat := by
  rw [checkedAdd_spec]
  unfold deadline
  split
  next h =>
    have sum := addNat a b h
    simp only [reserveDisabled]
    split
    next full =>
      have fullNat : (a+b).toNat = wordMax := by rw [full, disabledNat]
      have eq : min lastFinite (b.toNat + a.toNat) = lastFinite := by
        unfold lastFinite wordMax at *
        omega
      rw [eq]
      rfl
    next less =>
      have lessNat : (a+b).toNat ≠ wordMax := fun eq =>
        less (BitVec.eq_of_toNat_eq (eq.trans disabledNat.symm))
      have eq : min lastFinite (b.toNat + a.toNat) = (a+b).toNat := by
        unfold lastFinite wordMax at *
        omega
      rw [eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  next h =>
    have eq : min lastFinite (b.toNat + a.toNat) = lastFinite := by
      unfold lastFinite
      omega
    rw [eq]
    rfl

private theorem finiteOfLarge (now : Word) (a : Nat) (h : lastFinite ≤ a) :
    deadline now a = finite := by
  unfold deadline finite
  rw [Nat.min_eq_left (by omega)]

private theorem checkedTriple (p : Word) :
    ((checkedAdd p p).bind fun double => checkedAdd double p) =
      if 3*p.toNat < 2^64 then some (p+p+p) else none := by
  rw [checkedAdd_spec]
  split
  next h =>
    rw [Option.bind_some, checkedAdd_spec, addNat _ _ h]
    split <;> split <;> first | rfl | omega
  next h =>
    simp only [Option.bind_none]
    split <;> first | rfl | omega

private theorem checkedIdle_spec (now idle : Word) (d : Nat) (nz : idle ≠ 0)
    (pto : Option Word) (hp : pto = if d < 2^64 then some (BitVec.ofNat 64 d) else none) :
    checkedIdle now idle pto = deadline now (max idle.toNat (3*d)) := by
  rw [checkedIdle, if_neg nz, hp]
  by_cases fits : d < 2^64
  · rw [if_pos fits]
    let p : Word := BitVec.ofNat 64 d
    have pd : p.toNat = d := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    have reassoc (f : Word → Option Word) :
        ((checkedAdd p p).bind fun d => (checkedAdd d p).bind f) =
          (((checkedAdd p p).bind fun d => checkedAdd d p).bind f) := by
      cases checkedAdd p p <;> rfl
    change reserveDisabled ((checkedAdd p p).bind fun d => (checkedAdd d p).bind _) = _
    rw [reassoc, checkedTriple, pd]
    by_cases h3 : 3*d < 2^64
    · rw [if_pos h3, Option.bind_some]
      have h2' : p.toNat + p.toNat < 2^64 := by omega
      have p2 : (p+p).toNat = d+d := by rw [addNat _ _ h2', pd]
      have h3' : (p+p).toNat + p.toNat < 2^64 := by omega
      have p3 : (p+p+p).toNat = 3*d := by rw [addNat _ _ h3', p2, pd]; omega
      rw [reserveAdd]
      congr 1
      split <;> rw [p3] at * <;> omega
    · rw [if_neg h3, finiteOfLarge]
      · rfl
      · unfold lastFinite; omega
  · rw [if_neg fits, finiteOfLarge]
    · rfl
    · unfold lastFinite; omega

private theorem checkedPing_spec (i : Inputs) : checkedPing i.clockUs i.keepAliveMs = pingDeadline i := by
  unfold checkedPing pingDeadline
  split
  · rfl
  · split
    next h =>
      rw [finiteOfLarge]
      have := microsOverflow i.keepAliveMs h
      unfold lastFinite
      omega
    next h => rw [reserveAdd, microsExact _ (by omega)]

theorem arithmetic_equal : ArithmeticExpected := by
  intro i
  refine ⟨?_, checkedPing_spec i⟩
  have h := narrowIdle i.localUs i.peerMs
  unfold idleDeadline
  dsimp only
  by_cases z : effectiveIdle i.localUs i.peerMs = 0
  · have wz : idleWait i.localUs i.peerMs = 0 := by
      apply BitVec.eq_of_toNat_eq
      simp [h, z]
    simp [checkedIdle, wz, z]
  · have wn : idleWait i.localUs i.peerMs ≠ 0 := by
      intro hz
      rw [hz] at h
      have bound : wordMax ≠ 0 := by decide
      have low : 0 = min wordMax (effectiveIdle i.localUs i.peerMs) := h
      omega
    rw [if_neg z, checkedIdle_spec _ _ _ wn]
    · rw [h, deadlineCongruent]
    · have space : (2 : Word).toNat ≤ 2 := by decide
      simp only [PTOPeriodUncapped.period, space, true_and]
      split <;> rfl

end Quic.IdleReset
