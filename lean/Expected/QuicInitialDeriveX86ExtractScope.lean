import Expected.QuicHkdfExtractX86Trace
import Expected.QuicHkdfExtractStack

namespace Quic.InitialDerive.X86_64.Extract
open Quic.HkdfExtract (atByte within Stack)
open Quic.HkdfExtract.X86_64
open X86 Crypto.X86_64
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256.X86_64 (extract)

/-- The Extract entry stack pointer is low + 840. Its return slot,
the two ByteLists and the scratch allocation lie in the wrapper frame. -/
def text (base p : Val) : Prop :=
  within (shaAddress base) image.size p ∨
    ∃ r ∈ localBodies, within (routineAddress base r) r.image.size p

def grants (base low dst : Val) : Grants where
  read p := within low 1168 p ∨ within (shaAddress base) image.size p
  write p := within low 840 p ∨ within (atByte low 1040) 128 p ∨ within dst 32 p
  execute p := text base p

structure Area (base low dst : Val) : Prop where
  stack : Stack low 1248
  stackValid : ∀ p, within low 1248 p → canonical p = true
  outputEnd : dst.toNat + 32 ≤ 2^64
  outputValid : ∀ p, within dst 32 p → canonical p = true
  position : dst = atByte low 976
  shaEnd : (shaAddress base).toNat + image.size ≤ 2^64
  codeEnd : ∀ r ∈ localBodies, (routineAddress base r).toNat + r.image.size ≤ 2^64
  textValid : ∀ p, text base p → canonical p = true
  readOnly : ∀ p, text base p → ¬ within low 1248 p ∧ ¬ within dst 32 p

structure Images (base : Val) (mem : Mem) : Prop where
  sha : ImageLoaded (shaAddress base) mem
  bodies : ∀ r ∈ localBodies, r.Loaded (routineAddress base r) mem.read

end Quic.InitialDerive.X86_64.Extract
