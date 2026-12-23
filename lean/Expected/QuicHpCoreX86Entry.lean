import Expected.QuicHpCoreMemory
import Expected.QuicInitialDeriveX86Outcome
import Expected.QuicHpCoreX86Program
import Expected.QuicExpandLabelX86Outcome
import Expected.QuicTlsHashX86_64Registered

namespace Quic.HpCore.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)

abbrev OS := Quic.ExpandLabel.X86_64.OS
abbrev win := Quic.ExpandLabel.X86_64.win

def childPC (os : OS) (base : Val) : Val := if win os then base-42288 else base+75504
def bottom (s : Cpu) := s.regs.rsp - 1616
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 1616) 1624
def free (s : Cpu) (a : Val) := stackFree s a ∧ ¬within s.regs.rdx 16 a
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp
def pointers (s : Cpu) : Args := ⟨s.regs.rdi, s.regs.rsi, s.regs.rdx⟩

structure Entry (os : OS) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 153 ≤ 2^64
  code : readsImage s.mem.read base (x86Image (win os))
  codeSeparate : ∀ i < 153, free s (atByte base i)
  codeValid : ∀ i < 153, canonical (atByte base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 1616 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : Quic.HkdfExtract.Stack (s.regs.rsp-184) 192
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  buffers : Buffers (bottom s) 1624 (pointers s)
  argsValid : ∀ b ∈ [s.regs.rdi,s.regs.rsi,s.regs.rdx], ∀ i < 16, canonical (atByte b i) = true

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
  s.regs.rdx = t.regs.rdx ∧ returnPC s = returnPC t

end Quic.HpCore.X86_64
