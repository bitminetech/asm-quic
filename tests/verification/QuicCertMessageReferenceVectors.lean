import Expected.QuicCertMessageReference

open Quic.CertMessage

private def sourceByte (i : Nat) : UInt8 :=
  UInt8.ofNat (31 + 173 * i + i / 128)

private def checkEncoding (n : Nat) : IO Unit := do
  let src := (List.range n).map sourceByte
  match reference src with
  | .ok result =>
    if result != encoded src || result.length != messageSize n then
      throw (IO.userError s!"Certificate message mismatch for {n} bytes")
  | .error _ =>
    throw (IO.userError s!"ETHLIB failed to encode a {n}-byte Certificate message")

def main : IO Unit := do
  for n in [1:513] do
    checkEncoding n
    for offset in [8:16] do
      let exact := offset + messageSize n
      unless status n n offset exact == 0 &&
        status n 512 offset 560 == 0 &&
        status n (n - 1) offset exact == 2 &&
        status n 512 offset (exact - 1) == 1 do
        throw (IO.userError s!"Certificate status mismatch for count {n} and offset {offset}")
  for (n, src, offset, dst, expected) in
      [(0, 0, 0, 560, 2), (513, 512, 0, 560, 2), (2^64-1, 512, 0, 560, 2),
       (1, 1, 1, 0, 2), (1, 1, 2^64-1, 560, 2), (1, 1, 560, 560, 1),
       (1, 1, 0, 0, 1), (1, 1, 0, 14, 0)] do
    unless status n src offset dst == expected do
      throw (IO.userError s!"Certificate boundary status mismatch for {(n, src, offset, dst)}")
  IO.println "PASS ETHLIB Certificate reference wire and 16392 status cases"
