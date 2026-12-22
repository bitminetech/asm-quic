import Expected.QuicFinishedMacMemory
import Expected.QuicFinishedMacX86Path
import Expected.QuicExpandLabelX86Outcome
import Expected.QuicTlsHashX86_64Registered

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)

abbrev OS := Quic.ExpandLabel.X86_64.OS
abbrev win := Quic.ExpandLabel.X86_64.win

def expandPC (base : Val) := base - 17936
def hashPC (base : Val) := base - 528
def copyPC (base : Val) := base - 20160
def hmacPC (w : Bool) (base : Val) := Quic.ExpandLabel.X86_64.hmacPC w (expandPC base)
def bottom (s : Cpu) := s.regs.rsp - 1816
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 1816) 1824
def free (s : Cpu) (a : Val) := stackFree s a ∧ ¬within (s.regs.rbp+616) 32 a ∧ ¬within s.regs.rsi 32 a
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp
def count (s : Cpu) := (s.mem.readSize .q (s.regs.rbp+704+16)).toNat
def pointers (base : Val) (s : Cpu) : Args :=
  ⟨s.regs.rbp,s.regs.rdi,base+18807,s.regs.rsi,atByte (bottom s) 1496,atByte (bottom s) 1552⟩

structure Entry (os : OS) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 261 ≤ 2^64
  code : readsImage s.mem.read base (x86Image (win os))
  codeSeparate : ∀ i < 261, free s (atByte base i)
  codeValid : ∀ i < 261, canonical (atByte base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 1816 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : Quic.HkdfExtract.Stack (bottom s) 1824
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  buffers : Buffers (bottom s) 1824 (pointers base s)
  literal : Quic.ExpandLabel.collect s.mem.read (base+18807) 8 = label
  aligned : s.regs.rbp.toNat % 8 = 0
  layout : tlsLayout s.mem (s.regs.rbp + 704) (s.regs.rbp + 616)
  length : count s ≤ 7440

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
  s.regs.rbp = t.regs.rbp ∧ count s = count t ∧ returnPC s = returnPC t

end Quic.FinishedMac.X86_64
