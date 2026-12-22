import Expected.QuicReseedMemory
import Expected.QuicReseedX86Program
import Expected.QuicTlsHashX86_64Registered

namespace Quic.Reseed.X86_64
open X86
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Reseed.Registered

def key (s : Cpu) := s.regs.r15 + 224
def entropy (s : Cpu) := s.regs.rdi
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 696) 704
def keyFree (s : Cpu) (a : Val) := outside a (key s).toNat 32
def block (s : Cpu) := s.regs.rsp - 152
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

def readsImage (read : View) (base : Val) (text : List UInt8) : Prop :=
  ∀ i (h : i < text.length), read (base + BitVec.ofNat 64 i) = text[i].toBitVec

structure Entry (win : Bool) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 162 ≤ 2^64
  code : readsImage s.mem.read base (text win)
  codeSeparate : ∀ i < 162, let a := offset base i; stackFree s a ∧ keyFree s a
  codeValid : ∀ i < 162, canonical (offset base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 696 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAlign : s.regs.rsp.toNat % 16 = 8
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  stateEnd : s.regs.r15.toNat + 256 ≤ 2^64
  keyEnd : (key s).toNat + 32 ≤ 2^64
  keyAligned : (key s).toNat % 8 = 0
  entropyEnd : (entropy s).toNat + 32 ≤ 2^64
  entropyAligned : (entropy s).toNat % 8 = 0
  separate : ∀ p, Native.inside p (key s) 32 → stackFree s p ∧ canonical p = true
  entropyFree : ∀ p, Native.inside p (entropy s) 32 → stackFree s p ∧ keyFree s p ∧ canonical p = true
  shaLoaded : Crypto.X86_64.ImageLoaded (shaPC win base) s.mem
  shaEnd : (shaPC win base).toNat + Crypto.X86_64.image.size ≤ 2^64
  shaCanonical : ∀ p, Native.inside p (shaPC win base) Crypto.X86_64.image.size → canonical p = true
  shaSeparate : ∀ p, Native.inside p (shaPC win base) Crypto.X86_64.image.size →
    stackFree s p ∧ keyFree s p

inductive Path (base : Val) : Cpu → List Event → Cpu → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {i : Instr} {s t : Cpu} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = offset base off) (live : s.ms = none)
      (decoded : fetch base off s = some i)
      (rest : Path base (step i s) events t) :
      Path base s (observe s i :: events) t

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ key s = key t ∧ entropy s = entropy t ∧ returnPC s = returnPC t

end Quic.Reseed.X86_64
