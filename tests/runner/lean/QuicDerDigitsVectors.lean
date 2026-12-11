import Reference.QuicDerDigits

open Quic.DerDigits

private def check (bytes : List UInt8) (want : Nat) : Bool :=
  reference bytes == (0, BitVec.ofNat 64 want)

private def pairs : Bool :=
  (List.range 65536).all fun i =>
    let a := i / 256
    let b := i % 256
    let want := if 48 ≤ a ∧ a ≤ 57 ∧ 48 ≤ b ∧ b ≤ 57 then
      (a - 48) * 10 + (b - 48)
    else 2^64 - 1
    check [UInt8.ofNat a, UInt8.ofNat b] want

private def fourDigits : Bool :=
  (List.range 10000).all fun n =>
    check ([1000, 100, 10, 1].map fun place => UInt8.ofNat (48 + (n / place) % 10)) n

private def boundary : Bool :=
  let cases : List (String × Nat) :=
    [("", 0), ("00", 0), ("09", 9), ("2026", 2026), ("9999", 9999),
     ("18446744073709551616", 0), ("18446744073709551615", 2^64 - 1),
     ("/", 2^64 - 1), (":", 2^64 - 1), ("12x34", 2^64 - 1),
     ("18446744073709551617", 1)]
  cases.all (fun (s, n) => check s.toUTF8.data.toList n) && check [255] (2^64 - 1)

def main : IO Unit := do
  if pairs && fourDigits && boundary then
    IO.println "quic_der_digits: 65536 byte pairs, 10000 four-digit fields, 12 boundary inputs"
  else
    throw (IO.userError "quic_der_digits reference vector mismatch")
