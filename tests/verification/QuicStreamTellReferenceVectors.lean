import Reference.QuicStreamTell

open Quic.StreamTell

private def csv (xs : List Nat) :=
  String.intercalate "," (xs.map fun n => toString n ++ "ULL")

private def bytes (xs : List UInt8) :=
  if xs.isEmpty then "0" else String.intercalate "," (xs.map toString)

private def segment (pos start n seed : Nat) : Segment :=
  ⟨8208 + pos * 256, start, (List.range n).map fun i => UInt8.ofNat (seed + 71*pos + 37*i)⟩

private def vector (mode free seed : Nat) : IO Unit := do
  let old := (mode%3)*24
  let reserve := if mode = 19 then 800 else (seed%4)*8
  let extent := 24+old+free+(if mode = 19 then 0 else reserve)
  let count := if mode ≤ 7 then 1 else if mode < 11 then 2 else 0
  let n := if count = 0 then 0 else [1,7,8,9,17,73,128,216,8,64,9][mode]!
  let second := if count = 2 then 25 else 0
  let start := if mode = 6 then 19 else 11
  let next := start + n + (if mode = 10 then 11 else 0)
  let xs := if count = 0 then [] else [segment 0 start n seed] ++
    (if count = 2 then [segment 1 next second seed] else [])
  let terminal := mode = 2 ∨ mode = 8 ∨ mode = 9 ∨ mode = 11 ∨ mode = 12 ∨ mode = 13 ∨
    mode = 15 ∨ mode = 16 ∨ mode = 17 ∨ mode = 18
  let final : Word := if terminal then BitVec.ofNat 64 (11+n+second) else -1
  let f : Word := match mode with
    | 0 | 4 | 7 | 9 | 19 => 3
    | 2 | 8 | 12 | 17 => 64
    | 11 => 264
    | 13 => 328
    | 14 => 2
    | 15 => 65
    | 16 => 8448
    | 18 => 576
    | _ => 0
  let id : Word := if mode = 0 ∨ mode = 14 then -1 else if f &&& 1 = 0 then 1 else 0
  let acked : Word := if mode % 3 = 0 then 3 else 0x10000000b
  let maximum := if mode = 17 then 2^60-1 else 32
  let win := if mode = 17 then 64 else if mode = 12 then 2 else 32
  let tag := BitVec.ofNat 64 (2^63+seed)
  let code := BitVec.ofNat 64 (0x100000002+seed)
  let q : Request := ⟨extent,reserve,0xfedcba9800000000,0x7654321000000000,id,tag,code,acked,⟨512,1024⟩,win⟩
  let s : State := ⟨old,⟨⟨11,256,f⟩,final,⟨47,320,1⟩⟩,3,4,maximum,xs,[],[],false⟩
  let r := reference q s
  let actual := encoded q r
  let head := r.queue.headD ⟨0,0,[]⟩
  let freed := if r.freed then 1 else 0
  if r.count != old + actual.length || actual.length > free || actual.length > 512 then
    throw (IO.userError "invalid action accounting")
  if mode = 11 && r.actions.contains .fin then
    throw (IO.userError "FIN after receive reset")
  if mode = 2 && free = 40 && r.released.length != 1 then
    throw (IO.userError "missing exact-fit data")
  let fields := [mode,seed,old,extent,reserve,n,second,start,next,f.toNat,id.toNat,tag.toNat,
    code.toNat,acked.toNat,final.toNat,maximum,win,r.count,r.credit.stream.flags.toNat,
    r.credit.stream.consumed.toNat,r.credit.stream.advertised.toNat,r.ackTold.toNat,
    r.credit.connection.flags.toNat,r.credit.connection.consumed.toNat,
    r.credit.connection.advertised.toNat,r.peerDone,r.peerMax,freed,r.released.length,
    head.block,head.offset,head.data.length]
  IO.println ("{" ++ csv fields ++ ",{" ++ bytes actual ++ "},{" ++ bytes head.data ++ "}},")

def main : IO Unit := do
  IO.println "static const struct vector cases[] = {"
  for mode in List.range 20 do
    for free in [0,1,7,8,16,23,24,25,31,32,33,39,40,41,47,48,55,56,63,64,71,72,
        79,80,87,88,95,96,103,104,111,112,119,120,128,136,144,152,160,168,176,184,
        192,200,208,216,224,232,240,248,256,288,320,384,512] do
      for seed in [17,194] do
        vector mode free seed
  IO.println "};"
