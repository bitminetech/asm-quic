import Reference.QuicTPWrite

open Quic.TPWrite EthLib.Networking.Quic

-- Mirror the inputs of quic_tp_write_vectors.c. Only the reference encodes the wire here.
private def values : Array Varint :=
  #[0, 1, 63, 64, 16383, 16384, 1073741823, 1073741824, 549755813887]

private def connectionBytes (fill offset count : Nat) : List UInt8 :=
  (List.range count).map fun i =>
    let pos := offset + i
    let word := (0x0102030405060708 + pos / 8) ^^^ fill
    UInt8.ofNat (word >>> (8 * (pos % 8)))

private def vector (fill seed kind : Nat) (hk : kind < 22) : List UInt8 :=
  let value := fun i =>
    if seed = 9 then (4611686018427387903 : Varint)
    else if seed = 8 && i != 0 then (1152921504606846975 : Varint)
    else values[(seed + i) % 9]!
  let x : Input := ⟨value 0, value 1, value 2, value 3, decide (kind ≠ 0),
    connectionBytes fill 96 8, connectionBytes fill 240 (kind - 1)⟩
  have valid : Valid x := by
    constructor
    · simp [x, connectionBytes]
    · simp [x, connectionBytes]
      omega
    · simp [x, connectionBytes]
      intro h
      simp [h]
  let wire := reference x valid
  let header := UInt8.ofNat wire.length :: List.replicate 7 0
  let room := (List.range (88 - wire.length)).map fun i =>
    UInt8.ofNat (fill ^^^ (16 + wire.length + i))
  header ++ wire ++ room

def main : IO Unit := do
  IO.println "#define QUIC_TP_WRITE_LEAN 1"
  IO.println "static const unsigned char tp_write_lean[][96] = {"
  for fill in [0, 255] do
    for seed in [:10] do
      for kind in List.finRange 22 do
        let row := vector fill seed kind.val kind.isLt
        unless row.length == 96 do
          throw (IO.userError s!"invalid record length for seed {seed} and kind {kind}")
        IO.println ("{" ++ String.intercalate "," (row.map toString) ++ "},")
  IO.println "};"
