import Expected.QuicHkdfExtractMemory
import Expected.QuicHkdfExtractX86Program
import Expected.QuicHkdfExtractX86Scope
import Expected.QuicActionX86_64
import Expected.QuicZeroX86_64

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HkdfExtract.Registered

abbrev OS := Quic.Action.X86_64.OS
def win : OS → Bool | .windows => true | _ => false
def pointers (s : Cpu) : Inputs := ⟨s.regs.rdi,s.regs.rsi,s.regs.rdx⟩
def bottom (s : Cpu) := s.regs.rsp - 1224
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 1224) 1232
def free (s : Cpu) (a : Val) := stackFree s a ∧ ¬ within s.regs.rdx 32 a
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

structure Entry (os : OS) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 371 ≤ 2^64
  code : readsImage s.mem.read base (x86Image (win os))
  codeSeparate : ∀ i < 371, free s (atByte base i)
  codeValid : ∀ i < 371, canonical (atByte base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 1224 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  area : Area (hmacPC (win os) base) (bottom s) s.regs.rdx
  buffers : Buffers (bottom s) 1232 (pointers s)
  sourceValid : ∀ a, (a = s.regs.rdi ∨ a = s.regs.rsi) → a ≠ 0 →
    ∀ i < 32, canonical (atByte a i) = true
  copyEnd : (copyPC base).toNat + 11 ≤ 2^64
  copyLoaded : Quic.Copy.X86_64.HasImage (copyPC base) s.mem
  copySeparate : ∀ i < 11, free s (atByte (copyPC base) i) ∧ canonical (atByte (copyPC base) i) = true
  zeroEnd : (zeroPC base).toNat + 11 ≤ 2^64
  zeroLoaded : Quic.Zero.X86_64.HasImage (zeroPC base) s.mem
  zeroSeparate : ∀ i < 11, free s (atByte (zeroPC base) i) ∧ canonical (atByte (zeroPC base) i) = true
  crypto : Images (hmacPC (win os) base) s.mem

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ pointers s = pointers t ∧ returnPC s = returnPC t

end Quic.HkdfExtract.X86_64
