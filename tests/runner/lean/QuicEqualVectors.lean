import Reference.QuicEqual

open Quic.Equal

private def disjoint (flip : Option Nat) : ByteMemory := fun addr =>
  let i := addr.toNat % 64
  let byte := BitVec.ofNat 8 (239 * i + 61)
  if 64 ≤ addr.toNat && flip == some i then byte ^^^ 0x80 else byte

private def overlapping (different : Bool) : ByteMemory := fun addr =>
  let byte := BitVec.ofNat 8 (13 * (addr.toNat % 8) + 42)
  if different && addr == 71 then byte ^^^ 1 else byte

private def check (memory : ByteMemory) (a b : Address) (n : Nat) (expected : Address) : IO Unit := do
  let actual := reference memory a b n
  if actual != (0, expected) then
    throw (IO.userError s!"a={a} b={b} count={n}: expected (0, {expected}), got {actual}")

def main : IO Unit := do
  let mut cases := 0
  check (fun _ => 0) 0 0 0 1
  cases := cases + 1
  for n in [0:65] do
    check (disjoint none) 0 64 n 1
    check (disjoint none) 0 0 n 1
    check (overlapping false) 0 8 n 1
    check (overlapping false) 8 0 n 1
    cases := cases + 4
    if n < 64 then
      check (disjoint (some n)) 0 64 n 1
      cases := cases + 1
    for i in [0:n] do
      check (disjoint (some i)) 0 64 n 0
      cases := cases + 1
  check (overlapping true) 0 8 64 0
  check (overlapping true) 8 0 64 0
  cases := cases + 2
  IO.println s!"{cases} equality reference vectors passed"
