import Expected.QuicInitialDeriveMemory
import Expected.QuicInitialDeriveX86ExtractScope
import Expected.QuicInitialDeriveX86Program
import Expected.QuicExpandLabelX86Outcome
import Expected.QuicTlsHashX86_64Registered

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)

abbrev OS := Quic.ExpandLabel.X86_64.OS
abbrev win := Quic.ExpandLabel.X86_64.win

def extractPC (w : Bool) (base : Val) := hmacPC w base + 272
def expandPC (base : Val) := base - 784
def derivePC (base : Val) := base - 240
def bottom (s : Cpu) := s.regs.rsp - 1928
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 1928) 1936
def free (s : Cpu) (a : Val) := stackFree s a ∧ ¬within s.regs.rdi 96 a
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp
def count (s : Cpu) := (s.mem.readSize .q s.regs.rsi).toNat
def pointers (base : Val) (s : Cpu) : Args :=
  ⟨s.regs.rdi,s.regs.rsi,base+3952⟩

structure Entry (os : OS) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 429 ≤ 2^64
  code : readsImage s.mem.read base (x86Image (win os))
  codeSeparate : ∀ i < 429, free s (atByte base i)
  codeValid : ∀ i < 429, canonical (atByte base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 1928 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stack : Quic.HkdfExtract.Stack (bottom s) 1936
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  buffers : Buffers (bottom s) 1936 (pointers base s)
  literal : Quic.ExpandLabel.collect s.mem.read (base+3952) 60 = literals
  poolAligned : (base+3952).toNat % 8 = 0
  cidAligned : s.regs.rsi.toNat % 8 = 0
  dstAligned : s.regs.rdi.toNat % 8 = 0
  length : count s ≤ 20
  cidValid : ∀ i < 32, canonical (atByte s.regs.rsi i) = true
  poolValid : ∀ i < 60, canonical (atByte (base+3952) i) = true
  dstValid : ∀ i < 96, canonical (atByte s.regs.rdi i) = true

structure ExtractCode (os : OS) (base : Val) (s : Cpu) : Prop where
  area : Extract.Area (hmacPC (win os) base) (atByte (bottom s) 688) (atByte (bottom s) 1664)
  crypto : Extract.Images (hmacPC (win os) base) s.mem
  free : ∀ a, Extract.text (hmacPC (win os) base) a → stackFree s a

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
  count s = count t ∧ returnPC s = returnPC t

end Quic.InitialDerive.X86_64
