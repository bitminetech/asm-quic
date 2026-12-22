import Expected.QuicNextRxKeysMemory
import Expected.QuicNextRxKeysARM64Program
import Expected.QuicDeriveSecretARM64Invoke
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered

namespace Quic.NextRxKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte)

def childPC (base : Address) := base - 17936

def expandPC (base : Address) := base - 18512
def inner (s : State) := s.sp - 176
def bottom (s : State) := s.sp - 1680
def pointers (base : Address) (s : State) : Args := ⟨reg s 19,base+17343,childPC base+4782,inner s⟩
def writable (p : Args) (a : Address) := within (dst p) 48 a
def stack (s : State) := s.sp - 96
def free (s : State) (p : Address) := p.toNat < s.sp.toNat - 1680 ∨ s.sp.toNat ≤ p.toNat
def clear (s : State) (p : Address) := free s p ∧ ¬writable (pointers 0 s) p

structure Entry (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1680 ≤ s.sp.toNat
  codeEnd : base.toNat+140 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 140, clear s (offset base i)
  readStack : ∀ i < 12, s.mem.canRead (offset (stack s) (8*i)) 8 = true
  writeStack : ∀ i < 12, s.mem.canWrite (offset (stack s) (8*i)) 8 = true
  inputs : Buffers (bottom s) 1680 (pointers base s)
  labels : Quic.ExpandLabel.collect s.mem.read8 (childPC base+4782) 22 = Quic.DeriveKeys.labels
  roleRead : s.mem.canRead (reg s 19+16) 8 = true
  allowed : s.mem.read64 (reg s 19+16) = 0 ∨ s.mem.read64 (reg s 19+16) = 1
  update : Quic.ExpandLabel.collect s.mem.read8 (base+17343) 7 = label
  hpRead : ∀ i < 2, s.mem.canRead (offset (reg s 19+1640) (8*i)) 8 = true
  hpWrite : ∀ i < 2, s.mem.canWrite (offset (reg s 19+1928) (8*i)) 8 = true

def Public (s t : State) :=
  s.sp = t.sp ∧ reg s 19 = reg t 19 ∧ reg s 30 = reg t 30 ∧
    s.mem.read64 (reg s 19+16) = t.mem.read64 (reg t 19+16)

inductive Path (base : Address) : State → List Event → State → Prop
  | done (s) : Path base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 35) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (rest : Path base ((program base).evalInst i s) tail t) :
      Path base s (observe base k s :: tail) t

end Quic.NextRxKeys.ARM64
