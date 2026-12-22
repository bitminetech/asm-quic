import Expected.QuicInstallKeysMemory
import Expected.QuicInstallKeysARM64Program
import Expected.QuicDeriveSecretARM64Invoke
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered

namespace Quic.InstallKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte)

def childPC (base : Address) := base - 17808
def bottom (s : State) := s.sp - 1600
def pointers (base : Address) (s : State) : Args := ⟨reg s 19,reg s 0,reg s 1,reg s 2,childPC base+4782⟩
def stack (s : State) := s.sp - 96
def free (s : State) (p : Address) := p.toNat < s.sp.toNat - 1600 ∨ s.sp.toNat ≤ p.toNat
def clear (s : State) (p : Address) := free s p ∧ ¬writable (pointers 0 s) p

structure Entry (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1600 ≤ s.sp.toNat
  codeEnd : base.toNat+120 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 120, clear s (offset base i)
  readStack : ∀ i < 12, s.mem.canRead (offset (stack s) (8*i)) 8 = true
  writeStack : ∀ i < 12, s.mem.canWrite (offset (stack s) (8*i)) 8 = true
  inputs : Buffers (bottom s) 1600 (pointers base s)
  labels : Quic.ExpandLabel.collect s.mem.read8 (childPC base+4782) 22 = Quic.DeriveKeys.labels
  roleRead : s.mem.canRead (reg s 19+16) 8 = true
  allowed : s.mem.read64 (reg s 19+16) = 0 ∨ s.mem.read64 (reg s 19+16) = 1
  flagsRead : s.mem.canRead (record (pointers base s)) 8 = true
  flagsWrite : s.mem.canWrite (record (pointers base s)) 8 = true

def Public (s t : State) :=
  s.sp = t.sp ∧ reg s 19 = reg t 19 ∧ reg s 0 = reg t 0 ∧ reg s 1 = reg t 1 ∧
    reg s 2 = reg t 2 ∧ reg s 30 = reg t 30 ∧ s.mem.read64 (reg s 19+16) = t.mem.read64 (reg t 19+16)

inductive Path (base : Address) : State → List Event → State → Prop
  | done (s) : Path base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 30) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (rest : Path base ((program base).evalInst i s) tail t) :
      Path base s (observe base k s :: tail) t

end Quic.InstallKeys.ARM64
