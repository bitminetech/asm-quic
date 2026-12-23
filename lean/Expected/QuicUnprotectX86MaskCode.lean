import Expected.QuicUnprotectX86Route
import Expected.QuicMaskHeaderX86_64

namespace Quic.Unprotect.X86_64
open X86
open Quic.HkdfExtract (atByte within)

structure MaskCode (base : Val) (s : Cpu) : Prop where
  bound : (maskPC base).toNat + Quic.MaskHeader.X86_64.byteImage.length ≤ 2^64
  image : Quic.MaskHeader.X86_64.memoryImage (maskPC base) s.mem = Quic.MaskHeader.X86_64.byteImage
  clear : ∀ i < Quic.MaskHeader.X86_64.byteImage.length, free s (atByte (maskPC base) i)
  valid : ∀ i < Quic.MaskHeader.X86_64.byteImage.length, canonical (atByte (maskPC base) i) = true

def maskRead (s : Cpu) (a : Val) :=
  within (pointers s).hp.sample 24 a ∨ within (atByte (bottom s) 1616) 8 a

def maskWrite (s : Cpu) (a : Val) := within (pointers s).hp.sample 8 a

def maskExec (base a : Val) :=
  within (maskPC base) Quic.MaskHeader.X86_64.byteImage.length a

end Quic.Unprotect.X86_64
