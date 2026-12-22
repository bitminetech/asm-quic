import Expected.QuicHkdfExtractStack
import Reference.QuicHkdfExtract

namespace Quic.HkdfExtract

abbrev Reader := Addr → BitVec 8
abbrev WordReader := Addr → Addr

def input (m : Reader) (a : Addr) : Argument :=
  if a = 0 then none else some ((List.range 32).map fun i => UInt8.ofBitVec (m (atByte a i)))

structure Inputs where
  salt : Addr
  ikm : Addr
  dst : Addr

def Answer (p : Inputs) (before after : Reader) : Prop :=
  ∀ i : Fin 32, (reference (input before p.salt) (input before p.ikm))[i.val]? =
    some (UInt8.ofBitVec (after (atByte p.dst i.val)))

/-- Both source ranges are read before the destination is written. In
particular the master-secret call passes the same salt and output address. -/
def Source (low : Addr) (n : Nat) (a : Addr) : Prop :=
  a ≠ 0 → a.toNat + 32 ≤ 2^64 ∧ ∀ p, within a 32 p → ¬ within low n p

structure Buffers (low : Addr) (n : Nat) (p : Inputs) : Prop where
  salt : Source low n p.salt
  ikm : Source low n p.ikm
  dst : p.dst.toNat + 32 ≤ 2^64
  aligned : p.dst.toNat % 8 = 0
  apart : ∀ a, within low n a → ¬ within p.dst 32 a

def Post (low : Addr) (n : Nat) (p : Inputs) (before after : Reader) : Prop :=
  Answer p before after ∧
    ∀ a, ¬ within low n a → ¬ within p.dst 32 a → after a = before a

end Quic.HkdfExtract
