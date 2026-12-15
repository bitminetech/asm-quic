import Reference.QuicCheckAddr

namespace Quic.CheckEvent

abbrev Word := BitVec 64
abbrev Fields := Nat → Word

/-- Offsets are in bytes. An inaccessible word is never a source of data.
The machine proof must separately justify the extent of every actual load. -/
def bounded (room : Nat) (f : Fields) : Fields :=
  fun off => if off + 8 ≤ room then f off else 0

/-- The portable Event layout is an application interface. Its tag numbers,
fixed extents and field offsets are from docs/reference/node.md. -/
def body (f : Fields) : Bool :=
  let n := (f 0).toNat
  match (f 8).toNat with
  | 1 => decide (64 ≤ n ∧ (f 56).toNat < 65536 ∧ 64 + (f 56).toNat ≤ n ∧
      CheckAddr.valid (f 24).toNat (f 32).toNat)
  | 2 => decide (n = 120 ∧ (f 64).toNat ≤ 48 ∧ CheckAddr.valid (f 32).toNat (f 40).toNat)
  | 3 => decide (n = 32)
  | 4 => decide (32 + (f 24).toNat ≤ n)
  | 5 => decide (n = 24)
  | 6 | 7 => decide (n = 32 ∧ (f 24).toNat < 2^62)
  | _ => false

def reference (room : Nat) (fields : Fields) : Word :=
  let f := bounded room fields
  let n := (f 0).toNat
  if 16 ≤ room ∧ 16 ≤ n ∧ n % 8 = 0 ∧ n ≤ room ∧ body f then 1 else 0

def status : Word := 0

end Quic.CheckEvent
