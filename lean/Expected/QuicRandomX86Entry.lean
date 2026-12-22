import Expected.QuicCopyX86_64
import Expected.QuicRandomMemory
import Expected.QuicRandomX86Program
import Expected.QuicTlsHashX86_64Registered

namespace Quic.Random.X86_64
open X86
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

def key (s : Cpu) := s.regs.r15 + 224
def dst (s : Cpu) := s.regs.rdi
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 712) 720
def size (s : Cpu) := s.regs.rsi.toNat
def counter (s : Cpu) := key s + 32
def counterFree (s : Cpu) (a : Val) := outside a (counter s).toNat 8
def dstFree (s : Cpu) (a : Val) := outside a (dst s).toNat (size s)
def free (s : Cpu) (a : Val) := stackFree s a ∧ counterFree s a ∧ dstFree s a
def buf (s : Cpu) := s.regs.rsp - 168
def digestPtr (s : Cpu) := s.regs.rsp - 104
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

def readsImage (read : View) (base : Val) (text : List UInt8) : Prop :=
  ∀ i (h : i < text.length), read (base + BitVec.ofNat 64 i) = text[i].toBitVec

structure Entry (win : Bool) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 263 ≤ 2^64
  code : readsImage s.mem.read base (text win)
  codeSeparate : ∀ i < 263, free s (offset base i)
  codeValid : ∀ i < 263, canonical (offset base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 712 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAlign : s.regs.rsp.toNat % 16 = 8
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  stateEnd : s.regs.r15.toNat + 264 ≤ 2^64
  keyEnd : (key s).toNat + 40 ≤ 2^64
  keyAligned : (key s).toNat % 8 = 0
  dstEnd : (dst s).toNat + size s ≤ 2^64
  separate : ∀ p, Native.inside p (key s) 40 → stackFree s p ∧ dstFree s p ∧ canonical p = true
  dstSeparate : ∀ p, Native.inside p (dst s) (size s) → stackFree s p ∧ canonical p = true
  copyEnd : (copyPC base).toNat + 11 ≤ 2^64
  copyLoaded : Quic.Copy.X86_64.HasImage (copyPC base) s.mem
  copySeparate : ∀ i < 11, free s (offset (copyPC base) i) ∧ canonical (offset (copyPC base) i) = true
  shaLoaded : Crypto.X86_64.ImageLoaded (shaPC win base) s.mem
  shaEnd : (shaPC win base).toNat + Crypto.X86_64.image.size ≤ 2^64
  shaCanonical : ∀ p, Native.inside p (shaPC win base) Crypto.X86_64.image.size → canonical p = true
  shaSeparate : ∀ p, Native.inside p (shaPC win base) Crypto.X86_64.image.size →
    free s p

inductive Path (base : Val) : Cpu → List Event → Cpu → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {i : Instr} {s t : Cpu} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = offset base off) (live : s.ms = none)
      (decoded : fetch base off s = some i)
      (rest : Path base (step i s) events t) :
      Path base s (observe s i :: events) t

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ s.regs.r15 = t.regs.r15 ∧ dst s = dst t ∧ size s = size t ∧ returnPC s = returnPC t

end Quic.Random.X86_64
