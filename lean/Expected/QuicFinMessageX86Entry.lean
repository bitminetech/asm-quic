import Expected.QuicFinMessageMemory
import Expected.QuicFinMessageX86Path
import Expected.QuicFinishedMacX86Outcome
import Expected.QuicTlsHashX86_64Registered

namespace Quic.FinMessage.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.FinMessage.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)

abbrev OS := Quic.ExpandLabel.X86_64.OS
abbrev win := Quic.ExpandLabel.X86_64.win

def macPC (base : Val) := base - 2832
def bottom (s : Cpu) := s.regs.rsp - 1912
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 1912) 1920
def free (s : Cpu) (a : Val) := stackFree s a ∧ ¬within (s.regs.rbp+616) 32 a ∧ ¬within s.regs.rdi 36 a
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp
def count (s : Cpu) := (s.mem.readSize .q (s.regs.rbp+704+16)).toNat
def pointers (base : Val) (s : Cpu) : Args :=
  ⟨s.regs.rbp,s.regs.rsi,macPC base+18807,s.regs.rdi⟩

structure Entry (os : OS) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 73 ≤ 2^64
  code : readsImage s.mem.read base (x86Image)
  codeSeparate : ∀ i < 73, free s (atByte base i)
  codeValid : ∀ i < 73, canonical (atByte base i) = true
  target : canonical (macPC base) = true
  ret : canonical (returnPC s) = true
  stackLower : 1912 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : Quic.HkdfExtract.Stack (bottom s) 1920
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  buffers : Buffers (bottom s) 1920 (pointers base s)
  literal : Quic.ExpandLabel.collect s.mem.read (macPC base+18807) 8 = Quic.FinishedMac.label
  aligned : s.regs.rbp.toNat % 8 = 0
  layout : tlsLayout s.mem (s.regs.rbp + 704) (s.regs.rbp + 616)
  length : count s ≤ 7440

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
  s.regs.rbp = t.regs.rbp ∧ count s = count t ∧ returnPC s = returnPC t

end Quic.FinMessage.X86_64
