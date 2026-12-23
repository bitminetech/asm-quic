import Expected.QuicInitialInstallMemory
import Expected.QuicInitialDeriveX86Outcome
import Expected.QuicInitialInstallX86Program
import Expected.QuicExpandLabelX86Outcome
import Expected.QuicTlsHashX86_64Registered

namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)

abbrev OS := Quic.ExpandLabel.X86_64.OS
abbrev win := Quic.ExpandLabel.X86_64.win

open Quic.InitialDerive (literals)

def copyPC (base : Val) := base-52432
def childPC (base : Val) := base-49424
def roleWord (s : Cpu) := s.mem.readSize .q (s.regs.rbx+16)
def bottom (s : Cpu) := s.regs.rsp - 2136
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 2136) 2144
def free (s : Cpu) (a : Val) := stackFree s a ∧ ¬within (s.regs.rbx+344) 8 a ∧ ¬within (s.regs.rbx+616) 96 a
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp
def count (s : Cpu) := (s.mem.readSize .q s.regs.rdi).toNat
def pointers (base : Val) (s : Cpu) : Args :=
  ⟨s.regs.rbx,s.regs.rdi,childPC base+3952⟩

structure Entry (os : OS) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 260 ≤ 2^64
  code : readsImage s.mem.read base (x86Image (win os))
  codeSeparate : ∀ i < 260, free s (atByte base i)
  codeValid : ∀ i < 260, canonical (atByte base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 2136 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : Quic.HkdfExtract.Stack (bottom s) 2144
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  length : count s ≤ 20
  roleOK : roleWord s = 0 ∨ roleWord s = 1
  buffers : Buffers (bottom s) 2144 (pointers base s)
  literal : Quic.ExpandLabel.collect s.mem.read (childPC base+3952) 60 = literals
  poolAligned : (childPC base+3952).toNat % 8 = 0
  cidAligned : s.regs.rdi.toNat % 8 = 0
  connAligned : s.regs.rbx.toNat % 8 = 0
  cidValid : ∀ i < 32, canonical (atByte s.regs.rdi i) = true
  poolValid : ∀ i < 60, canonical (atByte (childPC base+3952) i) = true
  connValid : ∀ i < 840, canonical (atByte s.regs.rbx i) = true

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rbx = t.regs.rbx ∧ s.regs.rdi = t.regs.rdi ∧
  roleWord s = roleWord t ∧ count s = count t ∧ returnPC s = returnPC t

end Quic.InitialInstall.X86_64
