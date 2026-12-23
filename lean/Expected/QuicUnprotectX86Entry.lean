import Expected.QuicUnprotectMemory
import Expected.QuicInitialDeriveX86Outcome
import Expected.QuicUnprotectX86Program
import Expected.QuicExpandLabelX86Outcome
import Expected.QuicTlsHashX86_64Registered

namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)

abbrev OS := Quic.ExpandLabel.X86_64.OS
abbrev win := Quic.ExpandLabel.X86_64.win

def copyPC (base : Val) := base-4544
def childPC (base : Val) := base-1056
def maskPC (base : Val) := base-704
def pointers (s : Cpu) : Args := ⟨s.regs.rdi,s.regs.rsi,s.regs.rdx,s.regs.rcx,s.regs.r8⟩
def bottom (s : Cpu) := s.regs.rsp - 1728
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 1728) 1736
def free (s : Cpu) (a : Val) := stackFree s a ∧ ¬writable (pointers s) a
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

structure Entry (os : OS) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 298 ≤ 2^64
  code : readsImage s.mem.read base (x86Image (win os))
  codeSeparate : ∀ i < 298, free s (atByte base i)
  codeValid : ∀ i < 298, canonical (atByte base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 1728 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : Quic.HkdfExtract.Stack (bottom s) 1736
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  buffers : Buffers (bottom s) 1736 (pointers s)
  keyValid : ∀ i < 48, canonical (atByte s.regs.rdi i) = true
  packetValid : ∀ i < s.regs.rcx.toNat, canonical (atByte s.regs.rsi i) = true
  workValid : ∀ i < 3400, canonical (atByte s.regs.r8 i) = true

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ pointers s = pointers t ∧ returnPC s = returnPC t

end Quic.Unprotect.X86_64
