import Reference.QuicPbKey

private def check (input : Array UInt8) (length : Nat)
    (expected : Option (UInt8 × Nat × Nat)) : IO Unit := do
  let actual := Quic.PbKey.reference (input.extract 0 length).toList
  unless actual == expected do
    throw (IO.userError s!"extent {length}, header {input.extract 0 4}: {actual} != {expected}")

private def header (input : Array UInt8) (tag kind dataTag length : Nat) : Array UInt8 :=
  (((input.set! 0 (UInt8.ofNat tag)).set! 1 (UInt8.ofNat kind)).set! 2
    (UInt8.ofNat dataTag)).set! 3 (UInt8.ofNat length)

def main : IO Unit := do
  let initial := (Array.range 312).map fun index => UInt8.ofNat ((index + 8) * 137 + 47)
  let mut count := 0
  for kind in [0:256] do
    for length in [0:256] do
      let input := header initial 8 kind 18 length
      let expected :=
        if kind < 128 && length < 128 then some (UInt8.ofNat kind, 4, length) else none
      check input (length + 4) expected
      check input (length + 3) none
      check input (length + 5) none
      count := count + 3
  let mut input := initial
  for length in [0:128] do
    for tag in [0:256] do
      let expected := some (1, 4, length)
      check (header input tag 1 18 length) (length + 4) (if tag == 8 then expected else none)
      check (header input 8 1 tag length) (length + 4) (if tag == 18 then expected else none)
      count := count + 2
    input := (((header input 8 1 255 length).set! 0 18).set! 1 (UInt8.ofNat length)).set!
      (length + 2) 8
    input := input.set! (length + 3) 2
    check input (length + 4) none
    count := count + 1
  input := header input 8 2 18 33
  for length in [0:301] do
    check input length (if length == 37 then some (2, 4, 33) else none)
    count := count + 1
  check ((input.set! 37 8).set! 38 2) 39 none
  check ((input.set! 37 18).set! 38 0) 39 none
  unless count + 2 == 262575 do
    throw (IO.userError "unexpected fixture count")
  IO.println s!"PASS ETHLIB reference vectors {count + 2}"
