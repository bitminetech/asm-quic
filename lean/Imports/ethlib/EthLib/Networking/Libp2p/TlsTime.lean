module

public import EthLib.Networking.Libp2p.Tls
public import EthLib.Serialization.DerValues

/-! Declarations extracted verbatim from EthLib/Networking/Libp2p/Tls.lean
at c8ebfeda63e6603abb6e4db4531f2888bc6b49ec. -/

@[expose] public section

namespace EthLib.Networking.Libp2p.Tls

open EthLib.Serialization
open EthLib.Base (ensure)

/-- The Gregorian leap-year rule of certificate times (RFC 5280 §4.1.2.5). -/
def leapYear (year : Nat) : Bool :=
  -- A year divisible by 4 is a leap year, unless divisible by 100 and not by 400.
  year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)

/-- Gregorian month lengths, with February determined by the year. -/
def monthDays (year month : Nat) : Nat :=
  -- February has 29 days in a leap year and 28 otherwise.
  --
  -- April, June, September and November have 30 days, and the other months 31.
  if month = 2 then if leapYear year then 29 else 28
  else if month = 4 ∨ month = 6 ∨ month = 9 ∨ month = 11 then 30 else 31

/-- Seconds from 1970-01-01T00:00:00Z, negative before it (RFC 5280 §§4.1.2.5.1, 4.1.2.5.2). -/
def readTime (value : Der.Value) : Except TlsCertError Int := do
  let bytes := value.content.data.toList
  -- `Time ::= CHOICE { utcTime UTCTime, generalTime GeneralizedTime }`, tags 23 and 24.
  --
  -- §4.1.2.5: issuers write years through 2049 as UTCTime, but readers accept both forms.
  let yearLength ← if value.tag = 0x17 then pure 2
    else if value.tag = 0x18 then pure 4 else throw .certificate
  -- §4.1.2.5.1: YYMMDDHHMMSSZ, and §4.1.2.5.2: YYYYMMDDHHMMSSZ, with no fractional seconds.
  --
  -- So the seconds are present (X.690 §§11.7.2, 11.8.2) and the time ends with Z, 0x5A.
  ensure (bytes.length = yearLength + 11 ∧ bytes.getLast? = some 90) .certificate
  let rawYear ← decimal (bytes.take yearLength)
  -- §4.1.2.5.1: YY of 50 or more is 19YY, and YY below 50 is 20YY.
  let year := if yearLength = 2 then
      if rawYear < 50 then 2000 + rawYear else 1900 + rawYear else rawYear
  -- Not in RFC 5280: the year 0000 fails, since the day count below starts at year 1.
  ensure (0 < year) .certificate
  let rest := bytes.drop yearLength
  -- MM, DD, HH, MM and SS, two digits each.
  let month ← decimal (rest.take 2)
  let day ← decimal ((rest.drop 2).take 2)
  let hour ← decimal ((rest.drop 4).take 2)
  let minute ← decimal ((rest.drop 6).take 2)
  let second ← decimal ((rest.drop 8).take 2)
  -- X.680 §47.3, for UTCTime: months 01 to 12, a day of that month, hours 00 to 23.
  --
  -- Minutes and seconds 00 to 59: EthLib applies these UTCTime ranges to GeneralizedTime too.
  ensure (1 ≤ month ∧ month ≤ 12 ∧ 1 ≤ day ∧ day ≤ monthDays year month ∧
    hour < 24 ∧ minute < 60 ∧ second < 60) .certificate
  -- The days of the Gregorian years 1 to `year - 1`.
  let y := year - 1
  let beforeYear := 365 * y + y / 4 - y / 100 + y / 400
  -- The days of the months before `month` in `year`.
  let beforeMonth := ((List.range (month - 1)).map (fun m => monthDays year (m + 1))).sum
  -- 719162 days separate 0001-01-01 from 1970-01-01.
  let days := (Int.ofNat (beforeYear + beforeMonth + day - 1)) - 719162
  -- 86400 seconds a day, with no leap seconds.
  return days * 86400 + Int.ofNat (hour * 3600 + minute * 60 + second)

end EthLib.Networking.Libp2p.Tls
