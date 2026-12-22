import Expected.QuicBytesIsX86_64Call
import Expected.QuicCopyX86_64
import Expected.QuicPeerIDOkMemory
import Expected.QuicPeerIDOkX86Program
import Expected.QuicTlsHashX86_64Registered

namespace Quic.PeerIDOk.X86_64
open X86
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

def tls (s : Cpu) := s.regs.rbp
def host (s : Cpu) := tls s + 320
def expected (s : Cpu) := tls s + 656
def size (s : Cpu) := (s.mem.readSize .q (tls s + 312)).toNat
def extent (s : Cpu) := (s.mem.readSize .q (tls s + 648)).toNat
def stackFree (s : Cpu) (a : Val) := outside a (s.regs.rsp.toNat - 856) 864
abbrev free := stackFree
def buf (s : Cpu) := s.regs.rsp - 312
def digestPtr (s : Cpu) := s.regs.rsp - 152
def comparePC (base : Val) := base - 1872
def equalPC (base : Val) := comparePC base - 7392
def returnPC (s : Cpu) := s.mem.readSize .q s.regs.rsp

def readsImage (read : View) (base : Val) (text : List UInt8) : Prop :=
  ∀ i (h : i < text.length), read (base + BitVec.ofNat 64 i) = text[i].toBitVec

structure Entry (win : Bool) (base : Val) (s : Cpu) : Prop where
  pc : s.rip = base
  running : s.ms = none
  forward : s.flags.df = false
  codeEnd : base.toNat + 388 ≤ 2^64
  code : readsImage s.mem.read base (text win)
  codeSeparate : ∀ i < 388, free s (offset base i)
  codeValid : ∀ i < 388, canonical (offset base i) = true
  ret : canonical (returnPC s) = true
  stackLower : 856 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAlign : s.regs.rsp.toNat % 16 = 8
  stackValid : ∀ a, ¬stackFree s a → canonical a = true
  tlsEnd : (tls s).toNat + 704 ≤ 2^64
  tlsAligned : (tls s).toNat % 8 = 0
  hostBound : size s ≤ 128
  idBound : extent s ≤ 48
  separate : ∀ p, Native.inside p (tls s) 704 → stackFree s p ∧ canonical p = true
  compareLoaded : Quic.BytesIs.X86_64.HasImage (comparePC base) s.mem
  compareSeparate : ∀ i < 33, free s (offset (comparePC base) i) ∧ canonical (offset (comparePC base) i) = true
  equalLoaded : Quic.Equal.X86_64.HasImage (equalPC base) s.mem
  equalSeparate : ∀ i < 68, free s (offset (equalPC base) i) ∧ canonical (offset (equalPC base) i) = true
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
  s.regs.rsp = t.regs.rsp ∧ tls s = tls t ∧ extent s = extent t ∧ size s = size t ∧ returnPC s = returnPC t

end Quic.PeerIDOk.X86_64
