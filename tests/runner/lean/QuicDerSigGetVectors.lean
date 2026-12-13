import Reference.QuicDerSigGet

open Quic.DerSigGet
open EthLib.Base.ByteOrder (ofBE)
open EthLib.Serialization.Der (encodeEcdsaSignature)

private def word (width high : Nat) : List UInt8 :=
  List.replicate (32 - width) 0 ++ UInt8.ofNat high ::
    ((List.range (width - 1)).map fun i => UInt8.ofNat (17 * i + 5))

private def check (bytes : List UInt8) (found : Bool) (r s : Option (List UInt8)) :
    IO Unit := do
  let expected : Outcome := ⟨found, r, s⟩
  unless reference bytes bytes.length 8 64 == (0, some expected) do
    throw (IO.userError s!"Publication mismatch on {repr bytes}")
  let scalarPair := if found then do
    let a ← r
    let b ← s
    some (ofBE a, ofBE b)
    else none
  unless ethlibDecode bytes == scalarPair do
    throw (IO.userError s!"ETHLIB disagreement on {repr bytes}")

def main : IO Unit := do
  for width in [1:33] do
    for high in [1:256] do
      let r := word width high
      let s := word (33 - width) (256 - high)
      let bytes := (encodeEcdsaSignature (ofBE r) (ofBE s)).data.toList
      check bytes true (some r) (some s)
      check (bytes.take (bytes.length - 1)) false none none
      unless reference bytes bytes.length 7 64 == (1, none) &&
          reference bytes bytes.length 8 63 == (1, none) do
        throw (IO.userError "Sizing failure did not leave both outputs unpublished")
  let one := List.replicate 31 0 ++ [1]
  let two := List.replicate 31 0 ++ [2]
  check [48, 6, 2, 1, 1, 2, 1, 0] false (some one) none
  check [48, 7, 2, 1, 1, 2, 1, 2, 0] false (some one) (some two)
  check [48, 6, 2, 1, 0, 2, 1, 2] false none none
  check [48, 6, 2, 1, 128, 2, 1, 2] false none none
  check [48, 7, 2, 2, 0, 127, 2, 1, 2] false none none
  IO.println "quic_der_sig_get: 8160 canonical ETHLIB pairs checked with truncation, sizing and partial outputs"
