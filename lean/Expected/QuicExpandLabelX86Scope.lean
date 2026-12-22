import Expected.QuicHkdfExtractX86Scope

namespace Quic.ExpandLabel.X86_64
open X86 Crypto.X86_64
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256.X86_64 (expand)
open Quic.HkdfExtract (atByte within Stack)
open Quic.HkdfExtract.X86_64 (Grants)

def text (base p : Val) : Prop :=
  within (routineAddress base expand) expand.image.size p ∨
  within (routineAddress base key) key.image.size p ∨
  within (routineAddress base finish) finish.image.size p ∨
  within (shaAddress base) image.size p

def writable (low p : Val) : Prop :=
  within (atByte low 1064) 208 p ∨ within (atByte low 1272) 88 p ∨ within (atByte low 0) 864 p

def grants (base low : Val) : Grants where
  read p := (text base p ∨ within (atByte low 896) 56 p ∨ within (atByte low 952) 104 p ∨
    within (atByte low 1056) 8 p) ∨ writable low p
  write p := writable low p ∧ ¬ within (atByte low 856) 8 p
  execute p := text base p

structure Area (base low : Val) : Prop where
  stack : Stack low 1440
  stackValid : ∀ p, within low 1440 p → canonical p = true
  shaEnd : (shaAddress base).toNat + image.size ≤ 2^64
  codeEnd : ∀ r ∈ localBodies, (routineAddress base r).toNat + r.image.size ≤ 2^64
  textValid : ∀ p, text base p → canonical p = true
  readOnly : ∀ p, text base p → ¬ within low 1440 p

end Quic.ExpandLabel.X86_64
