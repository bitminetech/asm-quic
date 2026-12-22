import Expected.QuicMessageHashMemory
import Expected.QuicInstallKeysMemory
import Expected.QuicDeriveSecretX86Invoke
import Expected.QuicInstallKeysX86Program
import Expected.QuicTlsHashX86_64Registered

namespace Quic.InstallKeys.X86_64
open X86
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InstallKeys.Registered
open Quic.MessageHash

open Quic.HkdfExtract (within atByte)
def childPC (base : Val) := base - 17984
def bottom (s : Cpu) := s.regs.rsp - 1624
def pointers (base : Val) (s : Cpu) : Args := ⟨s.regs.rbx,s.regs.rdi,s.regs.rsi,s.regs.rdx,childPC base+4230⟩
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 1624) 1632
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

def readsImage (read : View) (base : Val) (text : List UInt8) : Prop :=
  ∀ i (h : i < text.length), read (base + BitVec.ofNat 64 i) = text[i].toBitVec

structure Entry (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 103 ≤ 2^64
  code : readsImage s.mem.read base x86Image
  codeSeparate : ∀ i < 103, let a := offset base i; stackFree s a ∧ ¬writable (pointers base s) a
  codeValid : ∀ i < 103, canonical (offset base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 1624 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAlign : s.regs.rsp.toNat % 16 = 8
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  inputs : Buffers (bottom s) 1632 (pointers base s)
  labels : Quic.ExpandLabel.collect s.mem.read (childPC base+4230) 22 = Quic.DeriveKeys.labels
  allowed : s.mem.readSize .q (s.regs.rbx+16) = 0 ∨ s.mem.readSize .q (s.regs.rbx+16) = 1
  roleValid : ∀ i < 8, canonical (offset (s.regs.rbx+16) i) = true
  flagsValid : ∀ i < 8, canonical (offset (record (pointers base s)) i) = true
  expandValid : canonical (childPC base) = true

inductive Path (base : Val) : Cpu → List Event → Cpu → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {i : Instr} {s t : Cpu} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = offset base off) (live : s.ms = none)
      (decoded : fetch base off s = some i)
      (rest : Path base (step i s) events t) :
      Path base s (observe s i :: events) t

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
    s.regs.rdx = t.regs.rdx ∧ s.regs.rbx = t.regs.rbx ∧ returnPC s = returnPC t ∧
  s.mem.readSize .q (s.regs.rbx+16) = t.mem.readSize .q (t.regs.rbx+16)

end Quic.InstallKeys.X86_64
