import Reference.QuicConnTell

open Quic.ConnTell

private def csv (xs : List Nat) :=
  String.intercalate "," (xs.map fun n => toString n ++ "ULL")

private def bytes (xs : List UInt8) :=
  if xs.isEmpty then "0" else String.intercalate "," (xs.map toString)

private def data (seed n : Nat) := (List.range n).map fun i => UInt8.ofNat (seed + 37*i)
private def word (n : Nat) := BitVec.ofNat 64 n

private def stream (seed mode i : Nat) : Quic.ConnTell.Stream :=
  let stop := mode % 4
  let final : Word := if i = 0 then 24 else if i = 1 ∧ stop = 2 then -1 else 11
  let flags : Word := if i = 2 then (if stop = 1 then 328 else 66)
    else if i = 0 then (if stop = 2 then 65 else 1)
    else if stop = 0 then 64 else if stop = 2 then 2 else 264
  let id : Word := if i = 1 ∧ stop = 2 then -1 else word (4*i + (if flags &&& 1 = 0 then 1 else 0))
  let queue := if i = 0 then [⟨8208,11,data seed 13⟩] else []
  ⟨i,word ((0xabc00000+i)*2^32+i),id,word (seed+i),word (2^32+seed+i),
    if i = 1 then 0x100000003 else 3,⟨11,256,flags⟩,final,3,queue⟩

private def slot (x : Quic.ConnTell.Stream) (r : Report) :=
  let out := (r.visits.lookup x.index).getD (prepare ⟨0,⟨0,0,0⟩,0,0⟩ x)
  let head := out.queue.headD ⟨0,0,[]⟩
  let fields := [x.index,x.id.toNat,x.credit.flags.toNat,x.finalSize.toNat,x.acked.toNat,
    out.credit.stream.flags.toNat,out.credit.stream.consumed.toNat,out.credit.stream.advertised.toNat,
    out.ackTold.toNat,if out.freed then 1 else 0,head.block,head.offset,head.data.length,out.released.length]
  "{" ++ csv fields ++ ",{" ++ bytes head.data ++ "}}"

private def vector (mode free seed : Nat) : IO Unit := do
  let old := (mode%3)*24
  let reserve := if mode = 23 then 0xffffffffffffffff else (seed%4)*8
  let extent := 24+old+free+(if mode = 23 then 0 else reserve)
  let phase := if mode < 12 ∨ 20 ≤ mode then 2 else [3,3,4,5,4,5,0,1][mode-12]!
  let flags := [2,2,2,2,1,1,1,1,3,5,0,4,4,5,4,5,4,0,7,6,2,1,2,2][mode]!
  let role := if mode = 14 then 1 else if mode = 12 ∨ mode = 16 then 0 else mode%2
  let len := [0,1,7,8,9,32,33,64,65,126,127,128][mode%12]!
  let key := data (seed+97) len
  let address := data (seed+19) 32
  let q : Request := ⟨extent,reserve,word phase,word role,0x7654321000000000,word (2^63+seed),
    0x100000011,address,key,3,word (2^40+seed),⟨512,1024⟩,32⟩
  let c : Cursor := ⟨old,⟨47,320,word (0x100000000+flags)⟩,4,32⟩
  let slots := [2,0,1].map (stream seed mode)
  let xs := if mode = 20 ∨ mode = 21 then [] else slots
  let r := reference q c xs
  let t := r.cursor
  if t.count != old + r.bytes.length || r.bytes.length > free || r.bytes.length > 512 then
    throw (IO.userError "invalid action accounting")
  if mode = 0 && free = 216 && r.bytes != connected q then
    throw (IO.userError "CONNECTED exact fit")
  if mode = 4 && free = 512 && (r.visits.map Prod.fst != [2,0,1] ||
      (r.visits.filter fun e => e.2.freed).length != 2) then
    throw (IO.userError "lost the successor of a released stream")
  let fields := [seed,old,extent,reserve,phase,role,c.flags.toNat,len,xs.length,t.count,
    t.flags.toNat,t.credit.consumed.toNat,t.credit.advertised.toNat,t.peerDone,t.peerMax]
  IO.println ("{" ++ csv fields ++ ",{" ++ String.intercalate "," (slots.map (fun x => slot x r)) ++
    "},{" ++ bytes r.bytes ++ "}},")

def main : IO Unit := do
  IO.println "static const struct vector cases[] = {"
  for mode in List.range 24 do
    for free in [0,1,7,8,16,23,24,25,31,32,33,39,40,41,47,48,49,55,56,63,64,65,72,80,88,96,
        104,112,120,128,144,160,176,192,208,215,216,217,224,240,248,255,256,264,272,280,296,
        304,312,320,328,336,352,360,368,376,384,392,400,416,424,448,480,512] do
      for seed in [17,194] do
        vector mode free seed
  IO.println "};"
