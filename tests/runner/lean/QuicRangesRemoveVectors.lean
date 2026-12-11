import Reference.QuicRangesRemove

open Quic.RangesRemove

def main : IO Unit := do
  let tags : List UInt64 := [0, 0xffffffffffffffff, 0x3344556677889900, 0x8000000000000000]
  let mut total := 0
  for capacity in [4, 6] do
    for entries in [0:256] do
      for ix in [0:10] do
        let index := if ix < 8 then ix else if ix = 8 then 2^63 else 2^64-1
        for tag in tags do
          let before (word : Nat) : UInt64 :=
            if word = 1 then (tag &&& 0xffffffffffffff00) ||| UInt64.ofNat entries
            else 0x1111111111111111 * UInt64.ofNat word + tag
          let mem (i : Nat) : UInt8 := ((before (i / 8)) >>> UInt64.ofNat (8 * (i % 8))).toUInt8
          let valid := entries ≤ capacity ∧ index < entries
          let expectedStatus : UInt64 := if valid then 0 else 2
          if status (count mem 8) index capacity != expectedStatus then
            throw (IO.userError s!"status mismatch at {(capacity, entries, index, tag)}")
          for word in [0:15] do
            let expected :=
              if valid ∧ word = 1 then before word - 1
              else if valid ∧ 2 + index * 2 ≤ word ∧ word < 2 + (entries - 1) * 2 then before (word+2)
              else before word
            for byte in [0:8] do
              if byteAfter mem 8 index capacity (8 * word + byte) !=
                  (expected >>> UInt64.ofNat (8 * byte)).toUInt8 then
                throw (IO.userError s!"byte mismatch at {(capacity, entries, index, tag, word, byte)}")
          total := total + 1
  IO.println s!"PASS all {total} focused vectors agree with the Lean reference for status and all 120 bytes"
