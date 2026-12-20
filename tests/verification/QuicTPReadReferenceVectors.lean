import Reference.QuicTPRead

open Quic.TPRead EthLib.Networking.Quic

private def ext (tag : UInt8) (data : Wire) : Wire :=
  tag :: UInt8.ofNat data.length :: data

private def num (tag : UInt8) (v : Varint) := ext tag (Varint.encodeList v)

private def token : Wire := (List.range 16).map (fun i => UInt8.ofNat (i + 64))

private def samples (ctx : Context) : List Wire :=
  let source := ext 15 ctx.initial
  let original := ext 0 ctx.original
  let retry := ext 16 ctx.retry
  let base := source ++ (if ctx.server then [] else original) ++ (if ctx.retried then retry else [])
  let limits := num 1 64 ++ num 3 1452 ++ num 4 16384 ++ num 5 100 ++ num 6 123 ++ num 7 456 ++
    num 8 1073741824 ++ num 9 0 ++ num 10 12 ++ num 11 25 ++ ext 12 [] ++ num 14 3
  let tokenField := ext 2 token
  let suffixes := [[], limits, tokenField, tokenField ++ limits, original, source, retry,
    ext 12 [0], ext 2 [], ext 2 (token.drop 1), ext 2 (0 :: token), ext 13 [1],
    num 1 0 ++ num 1 1, num 3 1199, num 3 1200, num 4 77, num 4 78,
    num 8 1152921504606846976, num 8 1152921504606846977,
    num 9 1152921504606846976, num 9 1152921504606846977,
    num 10 20, num 10 21, num 11 16383, num 11 16384,
    num 14 1, num 14 2, num 4 4611686018427387903, ext 1 [],
    ext 1 [64], ext 1 [0,1], ext 4 [64,1], [64], [1,64], [1,2,0],
    [64,1,64,1,3], ext 31 [2,3] ++ ext 31 [4], num 17 9,
    limits ++ [255], tokenField ++ [1,0], tokenField ++ tokenField]
  -- Move the token across every byte alignment and vary all its bytes.
  let aligned := (List.range 8).flatMap fun k =>
    let start := base ++ ext 31 (List.replicate k 0)
    [start ++ tokenField, start ++ ext 2 (List.replicate 16 255),
      start ++ tokenField ++ [1,0]]
  [[], source, original, retry, ext 15 [10,12], ext 15 (List.replicate 21 0),
    original ++ source, original ++ retry ++ source] ++
    suffixes.map (base ++ ·) ++ aligned ++ (List.range (base.length + 1)).map (base.take ·)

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
  for ctx in [Context.mk true false [1,2,3] [10,11] [20],
              Context.mk false false [1,2,3] [10,11] [20],
              Context.mk false true [1,2,3] [10,11] [20]] do
    for wire in samples ctx do
      unless wire.length ≤ 96 do throw (IO.userError "oversized test input")
      for before in [initial, prior] do
        let (status, s) := reference ctx before wire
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
