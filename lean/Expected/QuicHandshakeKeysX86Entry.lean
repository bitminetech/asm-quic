import Expected.QuicMessageHashMemory
import Expected.QuicHandshakeKeysMemory
import Expected.QuicHandshakeKeysX86Invoke
import Expected.QuicHandshakeKeysX86Program
import Expected.QuicTlsHashX86_64Registered

namespace Quic.HandshakeKeys.X86_64
open X86
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash

open Quic.HkdfExtract (within atByte)
def secretPC (base : Val) := base - 368
def installPC (base : Val) := base + 320
def extractPC (base : Val) := base - 752
def expandPC (base : Val) := base - 18208
def bottom (s : Cpu) := s.regs.rsp - 1720
def tls (s : Cpu) := s.regs.rbp
def count (s : Cpu) := (s.mem.readSize .q (tls s+704+16)).toNat
def pointers (base : Val) (s : Cpu) : Args :=
  ⟨s.regs.rbx,tls s,base+18352,Quic.InstallKeys.X86_64.childPC (installPC base)+4230⟩
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 1720) 1728
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

def readsImage (read : View) (base : Val) (text : List UInt8) : Prop :=
  ∀ i (h : i < text.length), read (base + BitVec.ofNat 64 i) = text[i].toBitVec

structure Entry (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 191 ≤ 2^64
  code : readsImage s.mem.read base x86Image
  codeSeparate : ∀ i < 191, let a := offset base i; stackFree s a ∧ ¬writable (pointers base s) a
  codeValid : ∀ i < 191, canonical (offset base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 1720 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAlign : s.regs.rsp.toNat % 16 = 8
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  inputs : Buffers (bottom s) 1728 (pointers base s)
  labels : Constants (pointers base s) s.mem.read
  allowed : s.mem.readSize .q (s.regs.rbx+16) = 0 ∨ s.mem.readSize .q (s.regs.rbx+16) = 1
  size : count s ≤ 7440
  separate : s.regs.rsp.toNat + 8 ≤ (tls s).toNat ∨ (tls s).toNat + 8168 ≤ s.regs.rsp.toNat - 1720
  secretValid : canonical (secretPC base) = true
  installValid : canonical (installPC base) = true
  extractValid : canonical (extractPC base) = true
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
  tls s = tls t ∧ count s = count t ∧
  s.mem.readSize .q (s.regs.rbx+16) = t.mem.readSize .q (t.regs.rbx+16)

end Quic.HandshakeKeys.X86_64
