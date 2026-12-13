import Reference.QuicDerIntGet

open Quic.DerIntGet

def main : IO Unit := do
  for width in [1:33] do
    for top in [1:256] do
      let bytes := List.replicate (32-width) 0 ++ [UInt8.ofNat top] ++
        ((List.range (width-1)).map fun j => UInt8.ofNat (j*13+7))
      let der := Quic.DerIntPut.reference bytes
      for start in [0:8] do
        let wrapped := List.replicate start 255 ++ der ++ [255, 128]
        let n := start + der.length
        unless reference wrapped wrapped.length start 8 32 == (0, some ⟨n, some bytes⟩) do
          throw (IO.userError s!"Canonical DER roundtrip failed at width {width}, leading byte {top}, offset {start}")
        unless reference wrapped (n-1) start 8 32 == (0, some ⟨0, none⟩) do
          throw (IO.userError s!"Truncated DER was accepted at width {width}, leading byte {top}, offset {start}")
        unless reference wrapped wrapped.length start 7 32 == (1, none) &&
            reference wrapped wrapped.length start 8 31 == (1, none) do
          throw (IO.userError "Insufficient output extent did not report status one")
  let malformed : List (List UInt8) := [[], [2], [2,0,1], [2,1,0], [2,1,128], [2,2,0,127],
      [2,129,1,1], [3,1,1], [2,33,1] ++ List.replicate 32 0]
  for bad in malformed do
    unless reference bad bad.length 0 8 32 == (0, some ⟨0, none⟩) do
      throw (IO.userError s!"Malformed DER was accepted: {repr bad}")
  IO.println "quic_der_int_get: 65280 ETHLIB encodings checked with truncation and independent output shortages"
