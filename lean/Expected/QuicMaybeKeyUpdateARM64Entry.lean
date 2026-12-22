import Expected.QuicMaybeKeyUpdateMemory
import Expected.QuicMaybeKeyUpdateARM64Program
import Expected.QuicMaybeKeyUpdateARM64Invoke
import Expected.QuicPhaseStartARM64Suffix

namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte)
open Quic.KeyUpdate (Args writable)

def updatePC (base : Address) := base - 53056
def timerPC (base : Address) := base + 176
def bottom (s : State) := s.sp-1920
def stack (s : State) := s.sp-96
def pointers (base : Address) (s : State) : Args :=
  ⟨reg s 19,updatePC base+17199,Quic.KeyUpdate.ARM64.childPC (updatePC base)+4782,
    stack s-144,stack s-144-176⟩
def free (s : State) (p : Address) := p.toNat < s.sp.toNat-1920 ∨ s.sp.toNat ≤ p.toNat
def clear (s : State) (p : Address) :=
  free s p ∧ ¬writable (pointers 0 s) p ∧ ¬timerWrites (reg s 19) p
def control (s : State) := gate (reg s 19) (reg s 27) s.mem.read8
def timing (s : State) := clock (reg s 19) (reg s 27) s.mem.read8

structure Entry (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1920 ≤ s.sp.toNat
  codeEnd : base.toNat+172 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 172, clear s (offset base i)
  readStack : ∀ i < 12, s.mem.canRead (offset (stack s) (8*i)) 8 = true
  writeStack : ∀ i < 12, s.mem.canWrite (offset (stack s) (8*i)) 8 = true
  layout : Bounds (bottom s) 1920 (reg s 19) (reg s 27)
  readConn : ∀ i ∈ [8,72,2008,2016,1352,2024], s.mem.canRead (reg s 19+i) 8 = true
  readConfig : s.mem.canRead (reg s 27+200) 8 = true

def Public (s t : State) :=
  s.sp = t.sp ∧ reg s 19 = reg t 19 ∧ reg s 27 = reg t 27 ∧ reg s 30 = reg t 30 ∧
    control s = control t ∧ timing s = timing t ∧
    s.mem.read64 (reg s 19+16) = t.mem.read64 (reg t 19+16)

inductive Path (base : Address) : State → List Event → State → Prop
  | done (s) : Path base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 43) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (rest : Path base ((program base).evalInst i s) tail t) :
      Path base s (observe base k s :: tail) t

end Quic.MaybeKeyUpdate.ARM64
