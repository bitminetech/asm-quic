import Expected.QuicMessageHashMemory
import Expected.QuicDeriveKeysMemory
import Expected.QuicDeriveSecretX86Invoke
import Expected.QuicDeriveKeysX86Program
import Expected.QuicTlsHashX86_64Registered

namespace Quic.DeriveKeys.X86_64
open X86
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveKeys.Registered
open Quic.MessageHash

open Quic.HkdfExtract (within atByte)
def expandPC (base : Val) := base - 544
def bottom (s : Cpu) := s.regs.rsp - 1528
def pointers (base : Val) (s : Cpu) : Args := ⟨s.regs.rdi,s.regs.rsi,base+4230⟩
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 1528) 1536
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

def readsImage (read : View) (base : Val) (text : List UInt8) : Prop :=
  ∀ i (h : i < text.length), read (base + BitVec.ofNat 64 i) = text[i].toBitVec

structure Entry (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 147 ≤ 2^64
  code : readsImage s.mem.read base x86Image
  codeSeparate : ∀ i < 147, let a := offset base i; stackFree s a ∧ ¬within s.regs.rsi 48 a
  codeValid : ∀ i < 147, canonical (offset base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 1528 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAlign : s.regs.rsp.toNat % 16 = 8
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  inputs : Buffers (bottom s) 1536 (pointers base s)
  labels : LiteralBytes (pointers base s) s.mem.read
  expandValid : canonical (expandPC base) = true

inductive Path (base : Val) : Cpu → List Event → Cpu → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {i : Instr} {s t : Cpu} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = offset base off) (live : s.ms = none)
      (decoded : fetch base off s = some i)
      (rest : Path base (step i s) events t) :
      Path base s (observe s i :: events) t

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.rdi = t.regs.rdi ∧ s.regs.rsi = t.regs.rsi ∧
    returnPC s = returnPC t

end Quic.DeriveKeys.X86_64
