import Reference.QuicOnClientHello

open Quic.TPRead (Wire Context)
open Quic.OnClientHello

private def be (v : Nat) : Wire := [UInt8.ofNat (v / 256),UInt8.ofNat v]
private def sized (v : Wire) := be v.length ++ v
private def ext (tag : Nat) (data : Wire) := be tag ++ sized data

private def body (extensions : Wire) (suites : Wire := [19,1]) : Wire :=
  [3,3] ++ List.replicate 32 165 ++ [0] ++ sized suites ++ [1,0] ++ sized extensions

private def samples : List Wire :=
  let version := ext 43 [4,3,3,3,4]
  let groups := ext 10 (sized [0,23,0,29])
  let sig := ext 13 (sized [8,7,4,3])
  let alpn := ext 16 (sized ([2,104,50,6] ++ Quic.AlpnLibp2p.protocol))
  let data := [15,2,10,11,4,2,64,123]
  let tp := ext 57 data
  let base := version ++ sig ++ alpn
  let common := base ++ tp
  let x := ext 29 (List.replicate 32 23)
  let p := ext 23 (List.replicate 65 29)
  let keys := fun v => ext 51 (sized v)
  let ok := common ++ groups ++ keys x
  let fields := [[],version,sig,alpn,tp,version ++ alpn ++ tp,version ++ sig ++ tp,
    base ++ groups,common,common ++ groups,common ++ ext 10 [0,2,0,23],
    common ++ ext 10 [0,2,0,77],ok,ok ++ [1],ok ++ [0,99,0,1],ok ++ tp,
    tp ++ groups ++ keys p ++ base,ok ++ keys p,common ++ keys p,
    common ++ keys (p ++ x),common ++ keys (x ++ p),common ++ keys (x ++ x),
    common ++ keys (ext 29 [1,2,3]),common ++ groups ++ keys [],
    common ++ keys (p ++ [1]),common ++ keys [0,29,0,32],
    common ++ ext 51 [0,1],common ++ ext 10 [0,1,0],
    common ++ ext 43 [1,3],common ++ ext 43 [2,3,4,5],
    version ++ sig ++ tp ++ ext 16 [0],version ++ alpn ++ tp ++ ext 13 [0],
    base ++ keys x ++ ext 57 [],base ++ keys p ++ ext 57 [15,2,11,10],
    base ++ keys x ++ ext 57 (data ++ data),ok ++ ext 100 [1,2,3]]
  let varied := (List.range 8).map fun i =>
    body (ext 99 (List.replicate i 255) ++ ok) [19,2,19,1]
  let wire := body ok
  let cuts := (List.range wire.length).map (wire.take ·)
  let cutBlock := (List.range ok.length).map fun n => body (ok.take n)
  let boundary := body (ok ++ ext 65535 (List.replicate (4080 - wire.length - 4) 0))
  let changed := [wire.set 0 1,wire.set 34 1,wire.set 39 2,wire.set 40 1,wire ++ [0],
    body ok [],body ok [19],body ok [19,2],body ok [19,1,0],wire.set 35 255,boundary]
  fields.map (body ·) ++ varied ++ cuts ++ cutBlock ++ changed

private def initial : State :=
  ⟨⟨⟨101,102,103,104,105,106,107,108,109⟩,none,77⟩,none⟩

private def bytes (v : Wire) :=
  "{" ++ String.intercalate "," (if v.isEmpty then ["0"] else v.map toString) ++ "}"

def main : IO Unit := do
  let ctx := Context.mk true false [] [10,11] []
  IO.println "static const struct vector cases[] = {"
  for wire in samples do
    unless wire.length ≤ 4080 do throw (IO.userError "oversized test input")
    for sent in [false,true] do
      let (status,post) := reference ctx sent initial wire
      let (group,off,count) := match post.selected with
        | none => (0,0,0)
        | some (.retry g) => (g,0,0)
        | some (.accept key) => (key.group,key.offset,key.count)
      let l := post.transport.limits
      let words := [l.idle,l.udp,l.maxData,l.localStream,l.remoteStream,l.streams,
        l.exponent,l.delay,l.cidLimit,post.transport.txMax]
      let fields := [toString sent.toNat,toString wire.length,bytes wire,
        toString status,toString group,toString off,toString count,
        "{" ++ String.intercalate "," (words.map fun x => toString x ++ "ULL") ++ "}"]
      IO.println ("{" ++ String.intercalate "," fields ++ "},")
  IO.println "};"
