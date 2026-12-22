import Expected.QuicKeyUpdateMemory
import Expected.QuicKeyUpdateARM64Program
import Expected.QuicHandshakeKeysARM64Outcome
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered

namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte)

def copyPC (base : Address) := base - 21184
def expandPC (base : Address) := base - 18656
def childPC (base : Address) := base - 18080
def nextPC (base : Address) := base - 144

def bottom (s : State) := s.sp - 1824
def inner (s : State) := s.sp - 144
def stack (s : State) := s.sp - 112
def pointers (base : Address) (s : State) : Args :=
  ⟨reg s 19,base+17199,childPC base+4782,inner s,inner s-176⟩
def free (s : State) (p : Address) := p.toNat < s.sp.toNat - 1824 ∨ s.sp.toNat ≤ p.toNat
def clear (s : State) (p : Address) := free s p ∧ ¬writable (pointers 0 s) p

structure Entry (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1824 ≤ s.sp.toNat
  codeEnd : base.toNat+504 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 504, clear s (offset base i)
  readStack : ∀ i < 14, s.mem.canRead (offset (stack s) (8*i)) 8 = true
  writeStack : ∀ i < 14, s.mem.canWrite (offset (stack s) (8*i)) 8 = true
  inputs : Buffers (bottom s) 1824 (pointers base s)
  labels : Constants (pointers base s) s.mem.read8
  allowed : role (pointers base s) s.mem.read8 = 0 ∨ role (pointers base s) s.mem.read8 = 1
  phaseBit : phase (pointers base s) s.mem.read8 = 0 ∨ phase (pointers base s) s.mem.read8 = 1
  roleRead : s.mem.canRead (reg s 19+16) 8 = true
  phaseRead : s.mem.canRead (reg s 19+1992) 8 = true
  phaseWrite : s.mem.canWrite (reg s 19+1992) 8 = true
  sentWrite : s.mem.canWrite (reg s 19+2016) 8 = true
  firstWrite : s.mem.canWrite (reg s 19+2000) 8 = true
  hpRead : ∀ i < 2, s.mem.canRead (offset (reg s 19+1688) (8*i)) 8 = true
  hpWrite : ∀ i < 2, s.mem.canWrite (offset (reg s 19+1688) (8*i)) 8 = true
  workRead : ∀ i k, i+k ≤ 32 → s.mem.canRead (offset (inner s) i) k = true
  workWrite : ∀ i k, i+k ≤ 32 → s.mem.canWrite (offset (inner s) i) k = true
  copyCode : Quic.Copy.ARM64.HasImage (copyPC base) s.mem
  copyFree : ∀ i < 56, clear s (offset (copyPC base) i)
  copyRead : ∀ a, a = reg s 19+1608 ∨ a = reg s 19+1896 →
    ∀ i k, i+k ≤ 48 → s.mem.canRead (offset a i) k = true
  copyWrite : ∀ a, a = reg s 19+1944 ∨ a = reg s 19+1608 →
    ∀ i k, i+k ≤ 48 → s.mem.canWrite (offset a i) k = true
  slotWrite : ∀ d i k, i+k ≤ 32 → s.mem.canWrite (offset (KeyUpdate.slot (pointers base s) d) i) k = true

def Public (s t : State) :=
  s.sp = t.sp ∧ reg s 19 = reg t 19 ∧ reg s 30 = reg t 30 ∧
    s.mem.read64 (reg s 19+16) = t.mem.read64 (reg t 19+16)

inductive Path (base : Address) : State → List Event → State → Prop
  | done (s) : Path base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 126) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (rest : Path base ((program base).evalInst i s) tail t) :
      Path base s (observe base k s :: tail) t

end Quic.KeyUpdate.ARM64
