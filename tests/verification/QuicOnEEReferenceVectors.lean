import Reference.QuicOnEE

open Quic.TPRead (Wire Context State)

private def sized (v : Wire) : Wire :=
  UInt8.ofNat (v.length / 256) :: UInt8.ofNat v.length :: v

private def ext (tag : UInt8) (data : Wire) : Wire := 0 :: tag :: sized data

private def samples (ctx : Context) : List Wire :=
  let protocol := [0,7,6] ++ Quic.AlpnLibp2p.protocol
  let alpn := ext 16 protocol
  let token := [2,16] ++ (List.range 16).map UInt8.ofNat
  let required : Wire := [0,3,1,2,3,15,2,10,11] ++ (if ctx.retried then [16,1,20] else [])
  let params := required ++ [4,2,64,123] ++ token
  let tp := ext 57 params
  let ok := tp ++ alpn
  let field := ext 99 [1,2,3]
  let bad := ext 16 (protocol.take 8 ++ [0])
  let cases := [[],alpn,tp,ok,alpn ++ tp,field ++ ok,tp ++ field ++ alpn,ok ++ field,
    tp ++ bad,bad ++ tp,ok ++ bad,ok ++ tp,ok ++ alpn,alpn ++ alpn ++ tp,
    tp ++ tp ++ alpn,tp ++ [0],ok ++ [0,99,0,1],ok ++ [0,16,255,255],
    ok ++ [0,57,0],ext 57 [] ++ alpn,alpn ++ ext 57 [15],
    alpn ++ ext 57 (params ++ [1,0]),ext 57 (params ++ token) ++ alpn,
    alpn ++ ext 57 required, ext 16 [] ++ tp,ext 16 (protocol ++ [0]) ++ tp,
    ext 16 [0,7,1,0,4,1,2,3,4] ++ tp, ext 16 [0,8,6,108,105,98,112,50,112] ++ tp]
  let shifted := (List.range 8).flatMap fun i =>
    let x := ext 99 (List.replicate i 255)
    [x ++ ok,x ++ alpn ++ tp,x ++ ok ++ [0],x ++ tp ++ bad]
  let cut := (List.range ok.length).map (ok.take ·)
  let truncated := (List.range (ok.length + 2)).map ((sized ok).take ·)
  (cases ++ shifted ++ cut).map sized ++ truncated ++ [sized ok ++ [0],[255,255]]

private def initial : State :=
  ⟨⟨101,102,103,104,105,106,107,108,109⟩,none,77⟩

-- A previously installed token must survive rejection and omission.
-- The high bit of the existing credit also tests unsigned comparison.
private def prior : State :=
  { initial with token := some (List.replicate 16 165), txMax := 2^63 + 1 }

private def bytes (v : Wire) :=
  "{" ++ String.intercalate "," (if v.isEmpty then ["0"] else v.map toString) ++ "}"

def main : IO Unit := do
  IO.println "static const struct vector cases[] = {"
  for ctx in [Context.mk false false [1,2,3] [10,11] [20],
              Context.mk false true [1,2,3] [10,11] [20]] do
    for wire in samples ctx do
      unless wire.length ≤ 96 do throw (IO.userError "oversized test input")
      for before in [initial, prior] do
        let (status, s) := Quic.OnEE.reference ctx before wire
        let l := s.limits
        let words := [l.idle,l.udp,l.maxData,l.localStream,l.remoteStream,l.streams,
          l.exponent,l.delay,l.cidLimit,s.txMax]
        let fields := [toString ctx.server.toNat, toString ctx.retried.toNat,
          toString wire.length,bytes wire,toString before.token.isSome.toNat,
          toString before.txMax ++ "ULL",toString status,
          "{" ++ String.intercalate "," (words.map fun x => toString x ++ "ULL") ++ "}",
          toString s.token.isSome.toNat,bytes (s.token.getD [])]
        IO.println ("{" ++ String.intercalate "," fields ++ "},")
  IO.println "};"
