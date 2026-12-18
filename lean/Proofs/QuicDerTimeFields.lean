import Proofs.QuicDerTimeScalar

namespace Quic.DerTime
open EthLib.Networking.Libp2p.Tls

abbrev DWord := BitVec 64

def digits (bs : List UInt8) : DWord := (Quic.DerDigits.reference bs).2

private def stepDecimal (n : Nat) (b : UInt8) : Except TlsCertError Nat := do
  EthLib.Base.ensure (48 ≤ b.toNat ∧ b.toNat ≤ 57) .certificate
  return n * 10 + (b.toNat - 48)

private theorem decimal_bound_aux (bs : List UInt8) (n p v : Nat) (lt : n < p)
    (ok : bs.foldlM stepDecimal n = .ok v) : v < p * 10 ^ bs.length := by
  induction bs generalizing n p with
  | nil => change Except.ok n = (Except.ok v : Except TlsCertError Nat) at ok
           cases ok
           simpa using lt
  | cons b bs ih =>
    by_cases h : 48 ≤ b.toNat ∧ b.toNat ≤ 57
    · simp only [List.foldlM_cons,stepDecimal,EthLib.Base.ensure,if_pos h,bind,Except.bind,
        pure,Except.pure] at ok
      rw [List.length_cons,Nat.pow_succ',← Nat.mul_assoc]
      exact ih (n*10+(b.toNat-48)) (p*10) (by omega) ok
    · simp [List.foldlM,stepDecimal,EthLib.Base.ensure,h,bind,Except.bind] at ok

theorem digits_ok {bs : List UInt8} {v : Nat} (h : decimal bs = .ok v)
    (len : bs.length ≤ 4) : (digits bs).toNat = v ∧ v < 10 ^ bs.length := by
  have b := decimal_bound_aux bs 0 1 v (by decide) h
  rw [Nat.one_mul] at b
  have u : 10 ^ bs.length ≤ 10 ^ 4 := Nat.pow_le_pow_right (by decide) len
  simp only [digits,Quic.DerDigits.reference,h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (show v < 2^64 by omega),b,and_self]

theorem digits_bad {bs : List UInt8} {e : TlsCertError} (h : decimal bs = .error e) :
    digits bs = -1 := by simp [digits,Quic.DerDigits.reference,h]

theorem lastDay (y m : Nat) : monthDays y m ≤ 31 := by
  unfold monthDays
  split <;> split <;> decide

def febTest (y : Nat) := if y % 100 = 0 then y / 100 else y

theorem leap_test (y : Nat) : leapYear y = true ↔ febTest y % 4 = 0 := by
  simp only [leapYear,febTest,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  split <;> omega

theorem nonFeb (y m : Nat) (lo : 1 ≤ m) (hi : m ≤ 12) (ne : m ≠ 2) :
    monthDays y m = 30 + ((m ^^^ (m >>> 3)) &&& 1) := by
  have ord : m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨
      m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases ord with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def restFields (y : Nat) (r : List UInt8) : Result :=
  fields y (digits (r.take 2)).toNat (digits ((r.drop 2).take 2)).toNat
    (digits ((r.drop 4).take 2)).toNat (digits ((r.drop 6).take 2)).toNat
    (digits ((r.drop 8).take 2)).toNat

theorem restFields_eq (y : Nat) (r : List UInt8) :
    encode (finish y r) = restFields y r := by
  by_cases pos : 0 < y
  case neg =>
    simp [restFields,fields,finish,EthLib.Base.ensure,pos,bind,Except.bind,encode]
  unfold restFields
  cases em : decimal (r.take 2)
  · rw [digits_bad em,fields,if_neg]
    · simp only [finish,EthLib.Base.ensure,if_pos pos,em,bind,Except.bind,encode]
    · intro bad
      have limit := lastDay y (digits (r.take 2)).toNat
      have huge : (-1 : DWord).toNat = 18446744073709551615 := rfl
      omega
  rename_i m
  rw [(digits_ok em (by simp only [List.length_take]; omega)).1]
  cases ed : decimal ((r.drop 2).take 2)
  · rw [digits_bad ed,fields,if_neg]
    · simp only [finish,EthLib.Base.ensure,if_pos pos,em,ed,bind,Except.bind,encode]
    · intro bad
      have limit := lastDay y m
      have huge : (-1 : DWord).toNat = 18446744073709551615 := rfl
      omega
  rename_i d
  rw [(digits_ok ed (by simp only [List.length_take]; omega)).1]
  cases eh : decimal ((r.drop 4).take 2)
  · rw [digits_bad eh,fields,if_neg]
    · simp only [finish,EthLib.Base.ensure,if_pos pos,em,ed,eh,bind,Except.bind,encode]
    · intro bad
      have limit := lastDay y m
      have huge : (-1 : DWord).toNat = 18446744073709551615 := rfl
      omega
  rename_i h
  rw [(digits_ok eh (by simp only [List.length_take]; omega)).1]
  cases ei : decimal ((r.drop 6).take 2)
  · rw [digits_bad ei,fields,if_neg]
    · simp only [finish,EthLib.Base.ensure,if_pos pos,em,ed,eh,ei,bind,Except.bind,encode]
    · intro bad
      have limit := lastDay y m
      have huge : (-1 : DWord).toNat = 18446744073709551615 := rfl
      omega
  rename_i i
  rw [(digits_ok ei (by simp only [List.length_take]; omega)).1]
  cases es : decimal ((r.drop 8).take 2)
  · rw [digits_bad es,fields,if_neg]
    · simp only [finish,EthLib.Base.ensure,if_pos pos,em,ed,eh,ei,es,bind,Except.bind,encode]
    · intro bad
      have limit := lastDay y m
      have huge : (-1 : DWord).toNat = 18446744073709551615 := rfl
      omega
  rename_i s
  rw [(digits_ok es (by simp only [List.length_take]; omega)).1]
  exact finish_eq y r em ed eh ei es

def afterYear (n : Nat) (bs : List UInt8) : Result :=
  let raw := digits (bs.take n)
  if raw = -1 then reject else restFields (normalYear n raw.toNat) (bs.drop n)

theorem year_eq (n : Nat) (bs : List UInt8) (size : n = 2 ∨ n = 4) :
    encode (do
      let v ← decimal (bs.take n)
      finish (normalYear n v) (bs.drop n)) = afterYear n bs := by
  unfold afterYear
  dsimp only
  cases e : decimal (bs.take n)
  · rw [if_pos (digits_bad e)]
    rfl
  rename_i v
  have len : (bs.take n).length ≤ 4 := by rw [List.length_take]; omega
  obtain ⟨eq,b⟩ := digits_ok e len
  have u : 10 ^ (bs.take n).length ≤ 10 ^ 4 := Nat.pow_le_pow_right (by decide) len
  have ne : digits (bs.take n) ≠ -1 := by
    intro h
    rw [h] at eq
    have huge : (-1 : DWord).toNat = 18446744073709551615 := rfl
    omega
  rw [if_neg ne,eq]
  exact restFields_eq _ _

def header (n : Nat) (bs : List UInt8) :=
  if bs.length = n + 11 ∧ bs.getLast? = some 90 then afterYear n bs else reject

def parsed (x : Input) : Result :=
  if x.tag = 23 then header 2 x.content else
  if x.tag = 24 then header 4 x.content else reject

theorem parsed_eq (x : Input) : reference x = parsed x := by
  rw [parseTime_eq]
  unfold parseTime width parsed
  split
  · unfold header
    split
    next ok =>
        simp only [bind,Except.bind,EthLib.Base.ensure,if_pos ok,pure,Except.pure]
        exact year_eq 2 x.content (Or.inl rfl)
    next bad => simp [bind,Except.bind,EthLib.Base.ensure,bad,encode]
  · split
    · unfold header
      split
      next ok =>
          simp only [bind,Except.bind,EthLib.Base.ensure,if_pos ok,pure,Except.pure]
          exact year_eq 4 x.content (Or.inr rfl)
      next bad => simp [bind,Except.bind,EthLib.Base.ensure,bad,encode]
    · rfl

end Quic.DerTime
