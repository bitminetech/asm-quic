import Expected.QuicAppKeysMemory
import Expected.QuicAppKeysARM64Program
import Expected.QuicAppKeysARM64Invoke
import Expected.QuicMessageHashARM64Invoke
import Expected.QuicTlsHashARM64Registered

namespace Quic.AppKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset)
open Quic.HkdfExtract (within atByte)

def secretPC (base : Address) := base - 608
def installPC (base : Address) := base + 128
def nextPC (base : Address) := base + 256
def bottom (s : State) := s.sp - 1776
def tls (s : State) := reg s 20
def count (s : State) := (s.mem.read64 (tls s + 704 + 16)).toNat
def pointers (base : Address) (s : State) : Args :=
  ⟨reg s 19,tls s,base+17560,Quic.NextRxKeys.ARM64.childPC (nextPC base)+4782,
    nextPC base+17343,s.sp-96-176⟩
def stack (s : State) := s.sp - 96
def free (s : State) (p : Address) := p.toNat < s.sp.toNat - 1776 ∨ s.sp.toNat ≤ p.toNat
def clear (s : State) (p : Address) := free s p ∧ ¬writable (pointers 0 s) p

structure Entry (base : Address) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  room : 1776 ≤ s.sp.toNat
  codeEnd : base.toNat+116 ≤ 2^64
  code : HasImage base s.mem
  codeFree : ∀ i < 116, clear s (offset base i)
  readStack : ∀ i < 12, s.mem.canRead (offset (stack s) (8*i)) 8 = true
  writeStack : ∀ i < 12, s.mem.canWrite (offset (stack s) (8*i)) 8 = true
  inputs : Buffers (bottom s) 1776 (pointers base s)
  labels : Constants (pointers base s) s.mem.read8
  size : count s ≤ 7440
  allowed : role (pointers base s) s.mem.read8 = 0 ∨ role (pointers base s) s.mem.read8 = 1
  separate : s.sp.toNat ≤ (tls s).toNat ∨ (tls s).toNat+8168 ≤ s.sp.toNat-1776

def Public (s t : State) :=
  s.sp = t.sp ∧ reg s 19 = reg t 19 ∧ reg s 30 = reg t 30 ∧
    tls s = tls t ∧ count s = count t ∧
    s.mem.read64 (reg s 19+16) = t.mem.read64 (reg t 19+16)

inductive Path (base : Address) : State → List Event → State → Prop
  | done (s) : Path base s [] s
  | next {k : Nat} {i : Instr} {s t : State} {tail}
      (site : k < 29) (pc : s.pc = offset base (4*k)) (live : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (rest : Path base ((program base).evalInst i s) tail t) :
      Path base s (observe base k s :: tail) t

end Quic.AppKeys.ARM64
