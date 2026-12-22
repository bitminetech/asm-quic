import Expected.QuicExpandLabelMemory
import Expected.QuicExpandLabelX86Program
import Expected.QuicExpandLabelX86Scope
import Expected.QuicActionX86_64
import Expected.QuicCopyX86_64

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.ExpandLabel.Registered

abbrev OS := Quic.Action.X86_64.OS
def win : OS → Bool | .windows => true | _ => false
def pointers (s : Cpu) : Args :=
  ⟨s.regs.rdi,s.regs.rsi,s.regs.rdx,s.regs.rcx,s.regs.r8,s.regs.r9,s.regs.r10⟩
def bottom (s : Cpu) := s.regs.rsp - 1432
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 1432) 1440
def free (s : Cpu) (a : Val) := stackFree s a ∧ ¬ within s.regs.r10 s.regs.r9.toNat a
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

structure Entry (os : OS) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 530 ≤ 2^64
  code : readsImage s.mem.read base (x86Image (win os))
  codeSeparate : ∀ i < 530, free s (atByte base i)
  codeValid : ∀ i < 530, canonical (atByte base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 1432 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  area : Area (hmacPC (win os) base) (bottom s)
  buffers : Buffers (bottom s) 1440 (pointers s)
  secretValid : ∀ i < 32, canonical (atByte s.regs.rdi i) = true
  labelValid : ∀ i < s.regs.rdx.toNat, canonical (atByte s.regs.rsi i) = true
  contextValid : ∀ i < s.regs.r8.toNat, canonical (atByte s.regs.rcx i) = true
  dstValid : ∀ i < s.regs.r9.toNat, canonical (atByte s.regs.r10 i) = true
  copyEnd : (copyPC base).toNat + 11 ≤ 2^64
  copyLoaded : Quic.Copy.X86_64.HasImage (copyPC base) s.mem
  copySeparate : ∀ i < 11, free s (atByte (copyPC base) i) ∧ canonical (atByte (copyPC base) i) = true
  bodiesFree : ∀ r ∈ Crypto.HMACSHA256.X86_64.localBodies, ∀ i < r.image.size,
    free s (atByte (Crypto.HMACSHA256.X86_64.routineAddress (hmacPC (win os) base) r) i)
  shaFree : ∀ i < Crypto.X86_64.image.size,
    free s (atByte (Crypto.HMACSHA256.X86_64.shaAddress (hmacPC (win os) base)) i)
  crypto : Quic.HkdfExtract.X86_64.Images (hmacPC (win os) base) s.mem

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ pointers s = pointers t ∧ returnPC s = returnPC t

end Quic.ExpandLabel.X86_64
