import Requirements.QuicMaskHeader

open Quic.MaskHeader

def main : IO UInt32 := do
  for width in [1, 2, 3, 4] do
    for first in [:256] do
      for seed in [:256] do
        let initBytes := (List.range 8).map fun i => if i = 0 then first else (seed + 37 * (8 + i)) % 256
        let mask := (List.range 8).foldl (fun word i =>
          word + (BitVec.ofNat 64 ((seed + 91*i) % 256) <<< (8*i))) (0#64)
        let state := initBytes.zipIdx.foldl (fun word (b, i) =>
          word + (BitVec.ofNat 64 b <<< (8*i))) (0#64)
        let out := referenceWord state (BitVec.ofNat 64 width) mask
        for i in [:8] do
          let initial := initBytes[i]!
          let m := (seed + 91*i) % 256
          let expected := if i = 0 then initial ^^^ (m &&& (if first ≥ 128 then 15 else 31))
            else if i ≤ width then initial ^^^ m else initial
          if (lane out i).toNat ≠ expected then
            IO.eprintln s!"mismatch {width} {first} {seed} {i}"
            return 1
  IO.println "PASS pinned EthLib reference (262144 lane vectors)"
  return 0
