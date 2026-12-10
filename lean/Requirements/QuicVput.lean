import Reference.QuicVput

namespace Quic.Vput

/-- Public width class and capacity decision used in the observation policy. -/
def widthClass (value : BitVec 64) : Nat :=
  if value.toNat < 64 then 1 else if value.toNat < 16384 then 2 else
    if value.toNat < 1073741824 then 4 else 8

def fits (value available : BitVec 64) : Bool :=
  decide (widthClass value ≤ available.toNat)

/-- Offset of wire byte i in the fixed 16-byte result. -/
def wireAddress (out : BitVec 64) (i : Nat) : BitVec 64 :=
  out + BitVec.ofNat 64 (8 + i)

end Quic.Vput
