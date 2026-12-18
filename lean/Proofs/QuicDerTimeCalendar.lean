import Reference.QuicDerTime

namespace Quic.DerTime

open EthLib.Networking.Libp2p.Tls

/-- The year preceding January under the ETHLIB convention. -/
def preceding (y : Nat) := 365 * y + y / 4 - y / 100 + y / 400

def months (year month : Nat) :=
  ((List.range (month - 1)).map (fun m => monthDays year (m + 1))).sum

/-- March-based count before the date, relative to 0000-03-01. -/
def march (year month day : Nat) : Nat :=
  let y := if month ≤ 2 then year - 1 else year
  let era := y / 400
  let yr := y - era * 400
  let mp := (month + 9) % 12
  let doy := (153 * mp + 2) / 5 + day - 1
  era * 146097 + (365 * yr + yr / 4 - yr / 100 + doy)

theorem cycles (y : Nat) :
    let era := y / 400
    let yr := y - era * 400
    era * 146097 + (365 * yr + yr / 4 - yr / 100) = preceding y := by
  dsimp only [preceding]
  omega

theorem yearSucc (y : Nat) (h : 0 < y) :
    preceding y = preceding (y-1) + 365 + (if leapYear y then 1 else 0) := by
  have div4 : y / 4 = (y-1) / 4 + if y % 4 = 0 then 1 else 0 := by split <;> omega
  have div100 : y / 100 = (y-1) / 100 + if y % 100 = 0 then 1 else 0 := by split <;> omega
  have div400 : y / 400 = (y-1) / 400 + if y % 400 = 0 then 1 else 0 := by split <;> omega
  unfold preceding leapYear
  rw [div4,div100,div400]
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  repeat' split
  all_goals omega

theorem months_formula (y m : Nat) (lo : 1 ≤ m) (hi : m ≤ 12) :
    months y m + 306 =
      (if m ≤ 2 then 0 else 365 + if leapYear y then 1 else 0) +
      (153 * ((m+9) % 12) + 2) / 5 := by
  have ord : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases ord with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    unfold months
    simp [List.range_succ,monthDays] <;> split <;> decide

theorem calendar (y m d : Nat) (year : 0 < y) (lo : 1 ≤ m) (hi : m ≤ 12) (day : 1 ≤ d) :
    march y m d = preceding (y-1) + months y m + d - 1 + 306 := by
  have eq := months_formula y m lo hi
  unfold march
  dsimp only
  rw [← Nat.add_assoc,cycles]
  have next := yearSucc y year
  split at eq <;> split <;> omega

end Quic.DerTime
