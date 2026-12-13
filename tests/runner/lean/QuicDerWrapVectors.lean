import Reference.QuicDerWrap

open Quic.DerWrap

def cases : List (Nat × List UInt8) :=
  [(0, [0]), (1, [1]), (127, [127]), (128, [129, 128]),
   (255, [129, 255]), (256, [130, 1, 0]), (257, [130, 1, 1]),
   (65280, [130, 255, 0]), (65535, [130, 255, 255])]

def main : IO Unit := do
  for tag in ([1, 4, 48, 160, 254] : List UInt8) do
    for (n, length) in cases do
      let contents := (List.range n).map (fun i => UInt8.ofNat (i * 137 + 61))
      let encoded := reference tag contents
      if encoded != tag :: length ++ contents then
        throw (IO.userError s!"incorrect canonical element for tag {tag}, length {n}")
      let bytes : ByteArray := ⟨encoded.toArray⟩
      match EthLib.Serialization.Der.headerAt bytes 0 bytes.size with
      | .error _ => throw (IO.userError s!"ETHLIB rejected tag {tag}, length {n}")
      | .ok h =>
        if h.tag != tag || h.offset != 0 || h.start != length.length + 1 || h.stop != bytes.size then
          throw (IO.userError s!"ETHLIB decoded an unexpected header for tag {tag}, length {n}")
  IO.println "PASS 45 independent DER reference and ETHLIB vectors"
