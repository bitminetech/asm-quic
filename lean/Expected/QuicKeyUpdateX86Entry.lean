import Expected.QuicMessageHashMemory
import Expected.QuicKeyUpdateMemory
import Expected.QuicHandshakeKeysX86Outcome
import Expected.QuicKeyUpdateX86Program
import Expected.QuicTlsHashX86_64Registered

namespace Quic.KeyUpdate.X86_64
open X86
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

open Quic.HkdfExtract (within atByte)
def copyPC (base : Val) := base - 20992
def expandPC (base : Val) := base - 18768
def childPC (base : Val) := base - 18224
def nextPC (base : Val) := base - 128
def bottom (s : Cpu) := s.regs.rsp - 1848
def work (s : Cpu) := s.regs.rsp - 136
def inner (s : Cpu) := s.regs.rsp - 144
def pointers (base : Val) (s : Cpu) : Args :=
  ⟨s.regs.rbx,base+17983,childPC base+4230,work s+32,inner s-136⟩
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 1848) 1856
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

def readsImage (read : View) (base : Val) (text : List UInt8) : Prop :=
  ∀ i (h : i < text.length), read (base + BitVec.ofNat 64 i) = text[i].toBitVec

structure Entry (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 444 ≤ 2^64
  code : readsImage s.mem.read base x86Image
  codeSeparate : ∀ i < 444, let a := offset base i; stackFree s a ∧ ¬writable (pointers base s) a
  codeValid : ∀ i < 444, canonical (offset base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 1848 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAlign : s.regs.rsp.toNat % 16 = 8
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  inputs : Buffers (bottom s) 1856 (pointers base s)
  labels : Constants (pointers base s) s.mem.read
  allowed : s.mem.readSize .q (s.regs.rbx+16) = 0 ∨ s.mem.readSize .q (s.regs.rbx+16) = 1
  phaseBit : s.mem.readSize .q (s.regs.rbx+1992) = 0 ∨ s.mem.readSize .q (s.regs.rbx+1992) = 1
  connValid : ∀ i < 2024, canonical (offset s.regs.rbx i) = true
  copyEnd : (copyPC base).toNat + 11 ≤ 2^64
  copyLoaded : Quic.Copy.X86_64.HasImage (copyPC base) s.mem
  copySeparate : ∀ i < 11, let a := offset (copyPC base) i
    stackFree s a ∧ ¬writable (pointers base s) a ∧ canonical a = true
  nextValid : canonical (nextPC base) = true
  childValid : canonical (childPC base) = true
  expandValid : canonical (expandPC base) = true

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

end Quic.KeyUpdate.X86_64
