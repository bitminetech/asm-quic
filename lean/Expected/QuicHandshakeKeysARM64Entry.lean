import Expected.QuicHandshakeKeysMemory
import Expected.QuicHandshakeKeysARM64Program
import Expected.QuicHandshakeKeysARM64Invoke
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered

namespace Quic.HandshakeKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte)

def secretPC (base : Address) := base - 432
def installPC (base : Address) := base + 304
def extractPC (base : Address) := base - 864
def expandPC (base : Address) := base - 18080
def bottom (s : State) := s.sp - 1696
def tls (s : State) := reg s 20
def count (s : State) := (s.mem.read64 (tls s + 704 + 16)).toNat
def pointers (base : Address) (s : State) : Args :=
  ⟨reg s 19,tls s,base+17584,Quic.InstallKeys.ARM64.childPC (installPC base)+4782⟩
def stack (s : State) := s.sp - 96
def free (s : State) (p : Address) := p.toNat < s.sp.toNat - 1696 ∨ s.sp.toNat ≤ p.toNat
def clear (s : State) (p : Address) := free s p ∧ ¬writable (pointers 0 s) p

structure Entry (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1696 ≤ s.sp.toNat
  codeEnd : base.toNat+176 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 176, clear s (offset base i)
  readStack : ∀ i < 12, s.mem.canRead (offset (stack s) (8*i)) 8 = true
  writeStack : ∀ i < 12, s.mem.canWrite (offset (stack s) (8*i)) 8 = true
  inputs : Buffers (bottom s) 1696 (pointers base s)
  labels : Constants (pointers base s) s.mem.read8
  size : count s ≤ 7440
  allowed : role (pointers base s) s.mem.read8 = 0 ∨ role (pointers base s) s.mem.read8 = 1
  separate : s.sp.toNat ≤ (tls s).toNat ∨ (tls s).toNat+8168 ≤ s.sp.toNat-1696

def Public (s t : State) :=
  s.sp = t.sp ∧ reg s 19 = reg t 19 ∧ reg s 30 = reg t 30 ∧
    tls s = tls t ∧ count s = count t ∧
    s.mem.read64 (reg s 19+16) = t.mem.read64 (reg t 19+16)

inductive Path (base : Address) : State → List Event → State → Prop
  | done (s) : Path base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 44) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (rest : Path base ((program base).evalInst i s) tail t) :
      Path base s (observe base k s :: tail) t

end Quic.HandshakeKeys.ARM64
