import Reference.QuicCrxCompact

open Quic.Reference.CrxCompact

def payload (caseNo i : Nat) : UInt8 :=
  UInt8.ofNat ((i + 8) * 97 + ((i + 8) / 16) * 11 + caseNo * 79)

def rangesFor (caseNo n first : Nat) (spread : Bool) : List Range := Id.run do
  let mut last := 0
  let mut out := []
  for j in [:n] do
    let start := if j == 0 then 0 else last + 1 + (j * 7 + caseNo) % 31
    let stop :=
      if j == 0 then first
      else if j + 1 == n && spread then capacity
      else start + 1 + (caseNo * 17 + j * 29) % 64
    out := ⟨start, stop⟩ :: out
    last := stop
  return out.reverse

def checkValid (caseNo n first taken : Nat) (spread : Bool) : Bool := Id.run do
  let base := if caseNo % 2 == 1 then 2 ^ 32 - 1 else 0
  let intervals := rangesFor caseNo n first spread
  let before : State := ⟨base, taken, intervals, payload caseNo⟩
  let (status, after) := compact before
  let drop := if n > 0 && taken == first then 1 else 0
  let expected := (intervals.drop drop).map fun r => (⟨r.start - taken, r.stop - taken⟩ : Range)
  if status != 0 || after.base != base + taken || after.taken != 0 || after.ranges != expected then
    return false
  let copied := (intervals.getLast?.map Range.stop).getD 0 - taken
  for i in [:capacity] do
    if after.block i != payload caseNo (if i < copied then i + taken else i) then
      return false
  return true

def boundary (i : Nat) : State × Nat :=
  let byte := fun j => UInt8.ofNat (3 * (j + 8) + 7 * i)
  let s : State := ⟨0, 1, [⟨0, 16⟩], byte⟩
  let max := maxCryptoOffset
  let allOnes := 2 ^ 64 - 1
  match i with
  | 0 => ({s with ranges := [⟨0, 16⟩, ⟨24, 32⟩, ⟨40, 56⟩, ⟨65, 70⟩, ⟨80, 95⟩]}, 2)
  | 1 => ({s with ranges := [⟨0, 16⟩, ⟨24, 32⟩, ⟨40, 56⟩, ⟨65, 70⟩, ⟨80, 95⟩]}, 2)
  | 2 => ({s with ranges := []}, 2)
  | 3 => ({s with ranges := [⟨0, 0⟩]}, 2)
  | 4 => ({s with ranges := [⟨1, 16⟩]}, 2)
  | 5 => ({s with taken := 17}, 2)
  | 6 => ({s with taken := allOnes}, 2)
  | 7 => ({s with ranges := [⟨0, 16⟩, ⟨16, 32⟩]}, 2)
  | 8 => ({s with ranges := [⟨0, 16⟩, ⟨15, 32⟩]}, 2)
  | 9 => ({s with ranges := [⟨0, 16⟩, ⟨24, 23⟩]}, 2)
  | 10 => ({s with base := max - 15}, 2)
  | 11 => ({s with base := allOnes}, 2)
  | 12 => ({s with ranges := [⟨0, allOnes⟩]}, 2)
  | 13 => ({s with ranges := [⟨0, capacity+1⟩]}, 1)
  | 14 => ({s with ranges := [⟨0, max⟩]}, 1)
  | 15 => ({s with ranges := [⟨0, 16⟩, ⟨24, capacity+1⟩]}, 1)
  | 16 => ({s with taken := 0, ranges := [], base := max}, 0)
  | 17 => ({s with taken := 0, ranges := [], base := max+1}, 2)
  | 18 => ({s with taken := 0, ranges := [⟨4, 16⟩]}, 0)
  | 19 => ({s with taken := 0, base := max-16}, 0)
  | 20 => ({s with taken := 0, ranges := [⟨0, capacity+1⟩]}, 1)
  | 21 => ({s with taken := 0, ranges := [⟨16, 16⟩]}, 2)
  | 22 => ({s with base := max-capacity, ranges := [⟨0, capacity+1⟩]}, 2)
  | _ => ({s with ranges := [⟨0, 16⟩, ⟨9, capacity+1⟩]}, 2)

def checkBoundary (i : Nat) : Bool := Id.run do
  let (before, expectedStatus) := boundary i
  let (status, after) := compact before
  if status != expectedStatus || after.base != before.base || after.taken != before.taken ||
    after.ranges != before.ranges then
    return false
  for j in [:capacity] do
    if after.block j != before.block j then return false
  return true

/-- This is the same case grid as the linked-image C fixture.
    The raw count-overflow variants both decode to a rejected fifth slot. -/
def main : IO Unit := do
  let mut cases := 1
  unless checkValid cases 0 0 0 false do
    throw (IO.userError "empty compaction")
  for taken in [:capacity + 1] do
    cases := cases + 1
    unless checkValid cases 1 capacity taken false do
      throw (IO.userError s!"capacity-length compaction {taken}")
  for n in [1:5] do
    for first in [1:65] do
      for taken in [:first + 1] do
        for spread in [:if n == 1 then 1 else 2] do
          cases := cases + 1
          unless checkValid cases n first taken (spread != 0) do
            throw (IO.userError s!"range compaction {n}, {first}, {taken}, {spread}")
  for i in [:24] do
    cases := cases + 1
    unless checkBoundary i do
      throw (IO.userError s!"metadata boundary {i}")
  if cases != 19114 then
    throw (IO.userError s!"unexpected case count {cases}")
  IO.println s!"PASS {cases} CRYPTO compaction reference vectors"
