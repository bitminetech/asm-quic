import Expected.QuicMessageHashMemory
import Expected.QuicNextRxKeysMemory
import Expected.QuicDeriveSecretX86Invoke
import Expected.QuicNextRxKeysX86Program
import Expected.QuicTlsHashX86_64Registered

namespace Quic.NextRxKeys.X86_64
open X86
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.NextRxKeys.Registered
open Quic.MessageHash

open Quic.HkdfExtract (within atByte)
def childPC (base : Val) := base - 18096
def expandPC (base : Val) := base - 18640
def tmp (s : Cpu) := s.regs.rsp - 136
def bottom (s : Cpu) := s.regs.rsp - 1704
def pointers (base : Val) (s : Cpu) : Args := ⟨s.regs.rbx,base+18111,childPC base+4230,tmp s⟩
def writable (p : Args) (a : Val) := within (dst p) 48 a
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 1704) 1712
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

def readsImage (read : View) (base : Val) (text : List UInt8) : Prop :=
  ∀ i (h : i < text.length), read (base + BitVec.ofNat 64 i) = text[i].toBitVec

structure Entry (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 125 ≤ 2^64
  code : readsImage s.mem.read base x86Image
  codeSeparate : ∀ i < 125, let a := offset base i; stackFree s a ∧ ¬writable (pointers base s) a
  codeValid : ∀ i < 125, canonical (offset base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 1704 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAlign : s.regs.rsp.toNat % 16 = 8
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  inputs : Buffers (bottom s) 1712 (pointers base s)
  labels : Quic.ExpandLabel.collect s.mem.read (childPC base+4230) 22 = Quic.DeriveKeys.labels
  allowed : s.mem.readSize .q (s.regs.rbx+16) = 0 ∨ s.mem.readSize .q (s.regs.rbx+16) = 1
  roleValid : ∀ i < 8, canonical (offset (s.regs.rbx+16) i) = true
  update : Quic.ExpandLabel.collect s.mem.read (base+18111) 7 = label
  hpValid : ∀ i < 16, canonical (offset (s.regs.rbx+1640) i) = true
  outValid : ∀ i < 16, canonical (offset (s.regs.rbx+1928) i) = true
  firstValid : canonical (expandPC base) = true
  expandValid : canonical (childPC base) = true

inductive Path (base : Val) : Cpu → List Event → Cpu → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {i : Instr} {s t : Cpu} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = offset base off) (live : s.ms = none)
      (decoded : fetch base off s = some i)
      (rest : Path base (step i s) events t) :
      Path base s (observe s i :: events) t

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rbx = t.regs.rbx ∧ returnPC s = returnPC t ∧
  s.mem.readSize .q (s.regs.rbx+16) = t.mem.readSize .q (t.regs.rbx+16)

end Quic.NextRxKeys.X86_64
