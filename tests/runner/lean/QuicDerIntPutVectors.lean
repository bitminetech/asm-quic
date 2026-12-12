import Reference.QuicDerIntPut

open Quic.DerIntPut

private def expected (src : Array UInt8) : List UInt8 := Id.run do
  let mut first := 0
  while first < 31 && src[first]! == 0 do
    first := first + 1
  let sign : List UInt8 := if src[first]!.toNat ≥ 128 then [0] else []
  let contents := sign ++ src.toList.drop first
  return [2, UInt8.ofNat contents.length] ++ contents

/-- The same source sequence as the target-side buffer fixtures. The alignment
sweep also advances the pseudo-random generator for each random-tail case. -/
def main : IO Unit := do
  let mut seed : UInt32 := 727751
  for skip in [0:32] do
    for top in [0:256] do
      for tail in [0:4] do
        for delta in [0:8] do
          let mut src : Array UInt8 := #[]
          for i in [0:32] do
            let byte ← if i < skip then pure 0 else if i = skip then pure top
              else if tail = 0 then pure 0 else if tail = 1 then pure 255
              else if tail = 2 then pure (i * 7)
              else do
                seed := seed * 1664525 + 1013904223
                pure (seed >>> 24).toNat
            src := src.push (UInt8.ofNat byte)
          if reference src.toList != expected src then
            throw (IO.userError s!"DER INTEGER mismatch at {skip}, {top}, {tail}, {delta}")
  IO.println "quic_der_int_put: 262144 vectors match the pinned ETHLIB reference"
