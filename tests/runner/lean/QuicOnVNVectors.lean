import Reference.QuicOnVN

namespace Quic.OnVN

private def wire (n form : Nat) : List UInt8 := (List.range n).map fun i =>
  if form = 4 then (if i % 4 = 0 then 1 else 0)
  else if form = 5 then 10
  else if i % 4 ≠ 3 then 0
  else if n ≥ 4 ∧
      ((form = 1 ∧ i / 4 = 0) ∨ (form = 2 ∧ i / 4 = n / 4 - 1) ∨
        (form = 3 ∧ i / 4 = (n / 4) / 2)) then 1
  else 2

private def connection (kind : Nat) : Connection :=
  ⟨if kind = 5 then 1 else 0, if kind = 6 then 4 else if kind = 7 then 0 else 1,
    if kind = 1 then 0xffffffffffffe7ff else if kind = 2 then 0x800
      else if kind = 3 then 0x1000 else if kind = 4 then 0x1800 else 0,
    17, 18, 19, 20, 21, 22⟩

def runVectors : IO Unit := do
  let mut cases := 0
  let large := #[65524, 65528, 65532, 65535]
  for i in [0:129 + large.size] do
    let n := if i < 129 then i else large[i-129]!
    for form in [0:6] do
      let versions := wire n form
      for kind in [0:8] do
        let before := connection kind
        let expected := if kind < 2 ∧ n ≠ 0 ∧ n % 4 = 0 ∧ (form = 0 ∨ form ≥ 4) then
          { before with
            state := 4
            flags := (before.flags ||| 4) &&& ~~~512
            error := 0
            reason := 7
            ptoCount := 0
            lossAt := -1
            closeAt := 0
            pingAt := -1 }
          else before
        let actual := reference versions before
        if actual ≠ (0, expected) then
          throw (IO.userError s!"length={n} form={form} connection={kind}: {repr actual}")
        cases := cases + 1
  IO.println s!"PASS {cases} Version Negotiation reference vectors"

end Quic.OnVN

def main : IO Unit := Quic.OnVN.runVectors
