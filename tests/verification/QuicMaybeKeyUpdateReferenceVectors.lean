import Reference.QuicMaybeKeyUpdate

open Quic.MaybeKeyUpdate

private def field (bytes : List UInt8) : String :=
  "{" ++ String.intercalate "," (bytes.map (toString ·.toNat)) ++ "}"

private def block (k n : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (k + (17+k)*i + 137*i*i + i/5)

private def gates (k : Word) : List Gate :=
  let g : Gate := ⟨2,8,-1,0,1000000,k,k⟩
  [g, {g with state := 0}, {g with state := 3}, {g with flags := 0},
   {g with flags := -9}, {g with previousUntil := 0}, {g with previousUntil := -2},
   {g with sent := 999999}, {g with configured := 1, sent := 0},
   {g with configured := 1, sent := 1}, {g with largest := -1},
   {g with first := k+1}, {g with first := -1},
   {g with flags := -1, largest := -2, first := 0},
   {g with configured := -1, sent := -2}, {g with configured := -1, sent := -1},
   {g with configured := 0x8000000000000000, sent := 0x7fffffffffffffff},
   {g with configured := 0x8000000000000000, sent := 0x8000000000000000},
   {g with first := 0x8000000000000000, largest := 0x7fffffffffffffff},
   {g with first := 0x7fffffffffffffff, largest := 0x8000000000000000}]

private def scalar (v : Word) := toString v.toNat ++ "ULL"

def main : IO Unit := do
  IO.println "static const struct sample vectors[] = {"
  for k in List.range 16 do
    let c := block k 32
    let s := block (k+128) 32
    let hp := block (255-k) 16
    let rx := block (3*k+2) 48
    let next := block (255-k+42) 48
    let n := BitVec.ofNat 64 k
    let clock : Clock := ⟨n+100,if k % 4 = 2 then -2 else n*5000,
      if k % 8 = 7 then -1 else n*1024,n*84,n*25,
      if k % 4 = 3 then 64 else n⟩
    for g in gates n do
      for role in [0,1] do
        for phase in [0,1] do
          let x : Quic.KeyUpdate.Input := ⟨role,phase,c,s,rx,next,hp⟩
          let out := reference g clock x
          let keys := out.map (·.keys)
          let ns := [g.state,g.flags,g.previousUntil,g.configured,g.sent,g.largest,g.first,
            clock.nextPN,clock.now,clock.smooth,clock.variance,clock.maxDelay,clock.count,
            role,phase,if out.isSome then 1 else 0,(keys.map (·.phase)).getD phase,
            (out.map (·.timing.phaseFirst)).getD g.first,
            (out.map (·.timing.previousUntil)).getD g.previousUntil,(keys.map (·.sent)).getD g.sent,
            (keys.map (·.packetNumber)).getD 0]
          let blocks := [c,s,rx,next,hp,(keys.map (·.client)).getD c,(keys.map (·.server)).getD s,
            (keys.map (·.previous)).getD [0],(keys.map (·.rx)).getD rx,
            (keys.map (·.tx)).getD [0],(keys.map (·.nextRx)).getD next]
          IO.println ("{" ++ String.intercalate "," (ns.map scalar ++ blocks.map field) ++ "},")
  IO.println "};"
