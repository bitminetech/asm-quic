import Expected.QuicInitialDeriveMemory
import Expected.QuicInitialDeriveX86Outcome
import Expected.QuicInitialKeysX86Program
import Expected.QuicExpandLabelX86Outcome
import Expected.QuicTlsHashX86_64Registered

namespace Quic.InitialKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)

abbrev OS := Quic.ExpandLabel.X86_64.OS
abbrev win := Quic.ExpandLabel.X86_64.win

open Quic.InitialDerive (Args Buffers literals)

def childPC (base : Val) := base+80
def bottom (s : Cpu) := s.regs.rsp - 2024
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 2024) 2032
def free (s : Cpu) (a : Val) := stackFree s a ∧ ¬within s.regs.rsi 96 a
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp
def count (s : Cpu) := (s.mem.readSize .q s.regs.rdi).toNat
def pointers (base : Val) (s : Cpu) : Args :=
  ⟨s.regs.rsi,s.regs.rdi,childPC base+3952⟩

structure Entry (os : OS) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 65 ≤ 2^64
  code : readsImage s.mem.read base (x86Image (win os))
  codeSeparate : ∀ i < 65, free s (atByte base i)
  codeValid : ∀ i < 65, canonical (atByte base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 2024 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : Quic.HkdfExtract.Stack (bottom s) 2032
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  buffers : Buffers (bottom s) 2032 (pointers base s)
  literal : Quic.ExpandLabel.collect s.mem.read (childPC base+3952) 60 = literals
  poolAligned : (childPC base+3952).toNat % 8 = 0
  cidAligned : s.regs.rdi.toNat % 8 = 0
  dstAligned : s.regs.rsi.toNat % 8 = 0
  cidValid : ∀ i < 32, canonical (atByte s.regs.rdi i) = true
  poolValid : ∀ i < 60, canonical (atByte (childPC base+3952) i) = true
  dstValid : ∀ i < 96, canonical (atByte s.regs.rsi i) = true

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧
  count s = count t ∧ returnPC s = returnPC t

end Quic.InitialKeys.X86_64
