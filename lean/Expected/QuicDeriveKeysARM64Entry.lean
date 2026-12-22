import Expected.QuicDeriveKeysMemory
import Expected.QuicDeriveKeysARM64Program
import Expected.QuicDeriveSecretARM64Invoke
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered

namespace Quic.DeriveKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte)

def expandPC (base : Address) := base - 576
def bottom (s : State) := s.sp - 1504
def pointers (base : Address) (s : State) : Args := ⟨reg s 0,reg s 1,base+4782⟩
def stack (s : State) := s.sp - 96
def free (s : State) (p : Address) := p.toNat < s.sp.toNat - 1504 ∨ s.sp.toNat ≤ p.toNat
def clear (s : State) (p : Address) := free s p ∧ ¬within (reg s 1) 48 p

structure Entry (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1504 ≤ s.sp.toNat
  codeEnd : base.toNat+164 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 164, clear s (offset base i)
  readStack : ∀ i < 12, s.mem.canRead (offset (stack s) (8*i)) 8 = true
  writeStack : ∀ i < 12, s.mem.canWrite (offset (stack s) (8*i)) 8 = true
  inputs : Buffers (bottom s) 1504 (pointers base s)
  labels : LiteralBytes (pointers base s) s.mem.read8
  pad : s.mem.canWrite (reg s 1+28) 4 = true

def Public (s t : State) :=
  s.sp = t.sp ∧ reg s 0 = reg t 0 ∧ reg s 1 = reg t 1 ∧ reg s 30 = reg t 30

inductive Path (base : Address) : State → List Event → State → Prop
  | done (s) : Path base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 41) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (rest : Path base ((program base).evalInst i s) tail t) :
      Path base s (observe base k s :: tail) t

end Quic.DeriveKeys.ARM64
