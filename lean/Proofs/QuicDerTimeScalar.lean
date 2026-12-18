import Proofs.QuicDerTimeCalendar
import Reference.QuicDerDigits

namespace Quic.DerTime

open EthLib.Networking.Libp2p.Tls

def timeWord (year month day hour minute second : Nat) : BitVec 64 :=
  (BitVec.ofNat 64 (march year month day) - 719468) * 86400 +
    BitVec.ofNat 64 (hour * 3600 + minute * 60 + second)

theorem utcSeconds {y m d : Nat} (pos : 0 < y) (lo : 1 ≤ m) (hi : m ≤ 12)
    (first : 1 ≤ d) (hour minute second : Nat) :
    timeWord y m d hour minute second =
    BitVec.ofInt 64 ((Int.ofNat (preceding (y-1) + months y m + d - 1) - 719162) * 86400 +
      Int.ofNat (hour * 3600 + minute * 60 + second)) := by
  have shift : Int.ofNat (preceding (y-1) + months y m + d - 1) - 719162 =
      (march y m d : Int) - 719468 := by
    change ((preceding (y-1) + months y m + d - 1 : Nat) : Int) - 719162 = _
    have := calendar y m d pos lo hi first
    omega
  rw [shift,BitVec.ofInt_add,BitVec.ofInt_mul,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_natCast]
  unfold timeWord
  rw [BitVec.sub_eq_add_neg]
  rfl

def normalYear (n raw : Nat) :=
  if n = 2 then if raw < 50 then 2000 + raw else 1900 + raw else raw

def finish (year : Nat) (rest : List UInt8) : Except TlsCertError Int := do
  EthLib.Base.ensure (0 < year) .certificate
  let month ← decimal (rest.take 2)
  let day ← decimal ((rest.drop 2).take 2)
  let hour ← decimal ((rest.drop 4).take 2)
  let minute ← decimal ((rest.drop 6).take 2)
  let second ← decimal ((rest.drop 8).take 2)
  EthLib.Base.ensure (1 ≤ month ∧ month ≤ 12 ∧ 1 ≤ day ∧ day ≤ monthDays year month ∧
    hour < 24 ∧ minute < 60 ∧ second < 60) .certificate
  return (Int.ofNat (preceding (year-1) + months year month + day - 1) - 719162) *
    86400 + Int.ofNat (hour * 3600 + minute * 60 + second)

def width (tag : UInt8) : Except TlsCertError Nat :=
  if tag = 23 then .ok 2 else if tag = 24 then .ok 4 else .error .certificate

def parseTime (x : Input) : Except TlsCertError Int := do
  let n ← width x.tag
  EthLib.Base.ensure (x.content.length = n + 11 ∧ x.content.getLast? = some 90) .certificate
  let raw ← decimal (x.content.take n)
  finish (normalYear n raw) (x.content.drop n)

theorem parseTime_eq (x : Input) : reference x = encode (parseTime x) := by
  unfold reference readTime
  unfold parseTime width
  split <;> simp only [List.toList_toArray] <;> first | rfl | (split <;> rfl)

def fields (y m d h i s : Nat) :=
  if 0 < y ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthDays y m ∧ h < 24 ∧ i < 60 ∧ s < 60
  then Result.mk 1 (timeWord y m d h i s) else reject

theorem finish_eq (y : Nat) (r : List UInt8) {m d h i s : Nat}
    (month : decimal (r.take 2) = .ok m)
    (day : decimal ((r.drop 2).take 2) = .ok d)
    (hour : decimal ((r.drop 4).take 2) = .ok h)
    (minute : decimal ((r.drop 6).take 2) = .ok i)
    (second : decimal ((r.drop 8).take 2) = .ok s) :
    encode (finish y r) = fields y m d h i s := by
  by_cases valid : 0 < y ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthDays y m ∧
      h < 24 ∧ i < 60 ∧ s < 60
  · simp only [fields,if_pos valid,finish,month,day,hour,minute,second,EthLib.Base.ensure,
      if_pos valid.1,if_pos valid.2,bind,Except.bind]
    rw [utcSeconds valid.1 valid.2.1 valid.2.2.1 valid.2.2.2.1]
    rfl
  · rw [fields,if_neg valid]
    by_cases pos : 0 < y
    · have bad := fun ok => valid ⟨pos,ok⟩
      simp only [finish,month,day,hour,minute,second,EthLib.Base.ensure,if_pos pos,
        if_neg bad,bind,Except.bind,encode]
    · simp only [finish,EthLib.Base.ensure,if_neg pos,bind,Except.bind,encode]

end Quic.DerTime
