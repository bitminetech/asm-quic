import Reference.QuicRxLimits

open Quic.RxLimits

private def check (fields : List Nat) : Bool :=
  match fields with
  | [seen, final, limit, connSeen, connLimit, endOffset, terminal,
      error, newSeen, newFinal, newConnSeen] =>
    let word := BitVec.ofNat 64
    let outcome := reference
      ⟨word seen, word final, word limit, word connSeen, word connLimit⟩
      ⟨word endOffset, word terminal⟩
    decide (outcome.decision.transportError = word error ∧ outcome.state =
      ⟨word newSeen, word newFinal, word limit, word newConnSeen, word connLimit⟩)
  | _ => false

def main : IO Unit := do
  let vectors ← IO.FS.readFile "tests/verification/quic_rx_limits_vectors.tsv"
  for line in ((vectors.splitOn "\n").drop 1).filter (!·.isEmpty) do
    let fields := line.splitOn "\t"
    let some words := fields.tail.mapM String.toNat? |
      throw (IO.userError s!"invalid fixture {line}")
    unless check words do
      throw (IO.userError s!"receive-credit vector failed: {line}")
  let limit := 2 ^ 62
  let unset := 2 ^ 64 - 1
  let values := #[0, 1, 2, limit - 1, limit, unset]
  let flags := #[0, 1, unset]
  for i in [0:139968] do
    let get (place : Nat) := values[(i / 6 ^ place) % 6]!
    let seen := get 0
    let final := get 1
    let maxStream := get 2
    let connSeen := get 3
    let maxConn := get 4
    let endOffset := get 5
    let terminal := flags[i / 6 ^ 6]!
    let extra := endOffset - seen
    let error :=
      if endOffset ≥ limit then 3
      else if endOffset > final ∨
        (terminal ≠ 0 ∧ (endOffset < seen ∨ final ≠ unset ∧ final ≠ endOffset)) then 6
      else if endOffset > maxStream ∨
        (extra > 0 ∧ (maxConn < connSeen ∨ maxConn - connSeen < extra)) then 3
      else 0
    let charge := if error = 0 then extra else 0
    let resultingFinal := if error = 0 ∧ terminal ≠ 0 then endOffset else final
    unless check [seen, final, maxStream, connSeen, maxConn, endOffset, terminal, error,
        seen + charge, resultingFinal, connSeen + charge] do
      throw (IO.userError s!"receive-credit edge case {i} failed")
  IO.println "PASS reference 139984 receive-credit vectors"
