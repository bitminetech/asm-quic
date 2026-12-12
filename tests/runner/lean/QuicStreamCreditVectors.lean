import Reference.QuicStreamCredit

open Quic.StreamCredit

private def check (fields : List Nat) : Bool :=
  match fields with
  | [w, consumed, advertised, flags, connectionW, connectionConsumed, connectionAdvertised,
      connectionFlags, final, newLimit, newFlags, connectionLimit, newConnectionFlags] =>
    let word := BitVec.ofNat 64
    let state : State :=
      ⟨⟨word consumed, word advertised, word flags⟩, word final,
        ⟨word connectionConsumed, word connectionAdvertised, word connectionFlags⟩⟩
    let expected : State :=
      ⟨⟨word consumed, word newLimit, word newFlags⟩, word final,
        ⟨word connectionConsumed, word connectionLimit, word newConnectionFlags⟩⟩
    decide (reference ⟨word w, word connectionW⟩ state = expected)
  | _ => false

def main : IO Unit := do
  let vectors ← IO.FS.readFile "tests/verification/quic_stream_credit_vectors.tsv"
  let lines := ((vectors.splitOn "\n").drop 1).filter (!·.isEmpty)
  for line in lines do
    let some words := (line.splitOn "\t").tail.mapM String.toNat? |
      throw (IO.userError s!"invalid fixture {line}")
    unless check words do
      throw (IO.userError s!"receive-credit vector failed: {line}")
  IO.println s!"PASS reference {lines.length} receive-credit vectors"
