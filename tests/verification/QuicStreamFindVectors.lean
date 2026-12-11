import Reference.QuicStreamFind

open Quic.StreamFind

def indexOf (position variant : Nat) : Word :=
  BitVec.ofNat 64 ((1048575 + 1048576 - 7919 * position - 17 * variant) % 1048576)

def idOf (position variant : Nat) : Word :=
  if position = 0 then 0
  else if position = 1 then 0x3fffffffffffffff
  else if position = 2 then noneWord
  else BitVec.ofNat 64 (position * 64 + variant)

def main : IO Unit := do
  let table := Quic.StreamAt.tableOffset 3
  let mut count := 0
  for variant in [:32] do
    for n in [:33] do
      let slots := (List.range n).map fun i => Slot.mk (indexOf i variant) (idOf i variant)
      for query in [:34] do
        let out := result (BitVec.ofNat 64 table) (idOf query variant) slots
        let expected := if query < n then
          BitVec.ofNat 64 (table + 352 * (indexOf query variant).toNat)
          else noneWord
        if out ≠ expected then
          throw (IO.userError s!"stream find mismatch at variant={variant}, length={n}, query={query}")
        count := count + 1
  IO.println s!"{count} stream lookup vectors matched"
