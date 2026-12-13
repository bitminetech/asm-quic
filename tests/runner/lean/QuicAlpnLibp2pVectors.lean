import Reference.QuicAlpnLibp2p

private def header (length : Nat) : List UInt8 :=
  [UInt8.ofNat (length / 256), UInt8.ofNat length]

private def token : List UInt8 := [6, 108, 105, 98, 112, 50, 112]

private def check (input : List UInt8) (accept : Bool) : IO Unit := do
  let expected : BitVec 64 × BitVec 64 := (0, if accept then 1 else 0)
  let actual := Quic.AlpnLibp2p.reference input
  unless actual == expected do
    throw (IO.userError s!"extent {input.length}, prefix {input.take 12}: {actual} != {expected}")

def main : IO Unit := do
  let single := header 7 ++ token
  let mut count := 0
  for size in [0:11] do
    check ((single ++ [0]).take size) (size == 9)
    count := count + 1
  for declared in [0:65536] do
    check (header declared ++ token) (declared == 7)
    count := count + 1
  for byte in [0:256] do
    for index in [0:7] do
      check (header 7 ++ token.set index (UInt8.ofNat byte)) (token[index]! == UInt8.ofNat byte)
      count := count + 1
  for size in [0:256] do
    for tokenFirst in [true, false] do
      for malformed in [false, true] do
        let declared := size + if malformed then 1 else 0
        let name := UInt8.ofNat declared :: (List.range size).map (fun i => UInt8.ofNat (97 + i % 26))
        let names := if tokenFirst then token ++ name else name ++ token
        check (header (size + 8) ++ names) (!malformed && size != 0)
        count := count + 1
  for size in [65534:65537] do
    let tail := size - 9
    let name := fun length => UInt8.ofNat length :: List.replicate length 97
    let payload := (List.replicate (tail / 256) (name 255)).flatten ++ name (tail % 256 - 1)
    check (header (size - 2) ++ token ++ payload) (size ≤ 65535)
    check (header (size - 2) ++ token ++ payload.set 0 0) false
    count := count + 2
  unless count == 68369 do
    throw (IO.userError s!"unexpected case count {count}")
  IO.println s!"PASS ETHLIB ALPN reference vectors {count}"
