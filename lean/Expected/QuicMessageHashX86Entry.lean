import Expected.QuicMessageHashMemory
import Expected.QuicMessageHashX86Program
import Expected.QuicTlsHashX86_64Registered

namespace Quic.MessageHash.X86_64
open X86
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

def hashPC (base : Val) := base + 22 + (-9174)
def shaPC (link : LinkProfile) (base : Val) := target link (hashPC base)
def tls (s : Cpu) := s.regs.rbp
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 712) 720
def tlsFree (s : Cpu) (a : Val) := outside a (tls s).toNat 8168
def count (s : Cpu) := (s.mem.readSize .q (tls s + 704 + 16)).toNat
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

def readsImage (read : View) (base : Val) (text : List UInt8) : Prop :=
  ∀ i (h : i < text.length), read (base + BitVec.ofNat 64 i) = text[i].toBitVec

structure Entry (link : LinkProfile) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 150 ≤ 2^64
  code : readsImage s.mem.read base x86Image
  codeSeparate : ∀ i < 150, let a := offset base i; stackFree s a ∧ tlsFree s a
  codeValid : ∀ i < 150, canonical (offset base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 712 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAlign : s.regs.rsp.toNat % 16 = 8
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  separate : s.regs.rsp.toNat + 8 ≤ (tls s).toNat ∨ (tls s).toNat + 8168 ≤ s.regs.rsp.toNat - 712
  tlsEnd : (tls s).toNat + 8168 ≤ 2^64
  aligned : (tls s).toNat % 8 = 0
  layout : tlsLayout s.mem (tls s + 704) (tls s + 616)
  tlsValid : ∀ a, ¬tlsFree s a → canonical a = true
  hashImage : memoryBytes s.mem (hashPC base) (image link).length = image link
  hashEnd : (hashPC base).toNat + (image link).length ≤ 2^64
  hashValid : ∀ i < (image link).length, canonical (offset (hashPC base) i) = true
  hashSeparate : ∀ i < (image link).length,
    let a := offset (hashPC base) i
    stackFree s a ∧ tlsFree s a
  shaLoaded : Crypto.X86_64.ImageLoaded (shaPC link base) s.mem
  shaEnd : (shaPC link base).toNat + Crypto.X86_64.image.size ≤ 2^64
  shaCanonical : ∀ p, Native.inside p (shaPC link base) Crypto.X86_64.image.size → canonical p = true
  shaSeparate : ∀ p, Native.inside p (shaPC link base) Crypto.X86_64.image.size →
    stackFree s p ∧ tlsFree s p

inductive Path (base : Val) : Cpu → List Event → Cpu → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {i : Instr} {s t : Cpu} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = offset base off) (live : s.ms = none)
      (decoded : fetch base off s = some i)
      (rest : Path base (step i s) events t) :
      Path base s (observe s i :: events) t

def Public (s t : Cpu) :=
  s.regs.rsp = t.regs.rsp ∧ tls s = tls t ∧ returnPC s = returnPC t ∧ count s = count t

end Quic.MessageHash.X86_64
