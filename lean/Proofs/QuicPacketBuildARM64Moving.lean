import Proofs.QuicPacketBuildCopy
import Proofs.QuicPacketBuildARM64Encode

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

def loopPC : VarField → Nat
  | .retry => 316

def nextPC (j : VarField) := loopPC j + 16

def progressPC (j : VarField) (n : Nat) := if n = 0 then nextPC j else loopPC j

structure Moving {os : OS} (a : Invocation os) (base : Bytes) (start : Nat)
    (j : VarField) (s : Arm64.State) (i n : Nat) : Prop where
  active : Active a s (progressPC j n) a.b.cursor
  sprec : reg s 26 = a.b.sprec
  token : reg s 25 = BitVec.ofNat 64 (retryCount a.b)
  dest : reg s 0 = fieldDest a.b start i
  filled : Copying os.profile a.b start j base (bytes s.mem) i
  remaining : i+n = (j.encoded a.b).length
  source : reg s 1 = fieldSource os.profile a.b j i
  endPtr : reg s 3 = fieldDest a.b start (j.encoded a.b).length

def iterLog (p : Profile) (b : Buffers) (start : Nat) (j : VarField) (i : Nat) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (loopPC j),4,[(.read,fieldSource p b j i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (loopPC j + 4),4,[(.write,fieldDest b start i,1)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (loopPC j + 8),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (loopPC j + 12),4,[]⟩]

def fieldCopyLog (p : Profile) (b : Buffers) (start : Nat) (j : VarField) (i : Nat) : Nat → List Event
  | 0 => []
  | n+1 => iterLog p b start j i ++ fieldCopyLog p b start j (i+1) n

theorem fieldCopyCost (p : Profile) (b : Buffers) (start : Nat) (j : VarField) (i n : Nat) :
    (fieldCopyLog p b start j i n).length = 4*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [fieldCopyLog,List.length_append,ih]
    have len : (iterLog p b start j i).length = 4 := rfl
    omega

variable {start : Nat} {base : Bytes} {j : VarField} {i n : Nat}

theorem iterScope (e : Loaded l a) (reach : a.b.start + start + (j.encoded a.b).length ≤ 1184)
    (hit : i < (j.encoded a.b).length) :
    Scoped os.profile a.b (iterLog os.profile a.b start j i) := by
  have g := e.geometry
  unfold iterLog
  refine Scoped.cons (g.observed (d := (loopPC j))
    (by rw [size os];cases j <;> decide) (by decide) (singleAccess
      (x := (.read,fieldSource os.profile a.b j i,1)) (show reads os.profile a.b (fieldSource os.profile a.b j i) 1 from
      .inr (.inr (.inr (g.fieldRead hit)))))) ?_
  refine Scoped.cons (g.observed (d := (loopPC j + 4))
    (by rw [size os];cases j <;> decide) (by decide) (singleAccess
      (x := (.write,fieldDest a.b start i,1)) (show writes os.profile a.b (fieldDest a.b start i) 1 from .inr (.inr (.inl (g.fieldWrite reach hit)))))) ?_
  refine Scoped.cons (g.observed (d := (loopPC j + 8))
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (loopPC j + 12))
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

theorem fieldCopyScope (e : Loaded l a) (reach : a.b.start + start + (j.encoded a.b).length ≤ 1184)
    (eq : i+n = (j.encoded a.b).length) :
    Scoped os.profile a.b (fieldCopyLog os.profile a.b start j i n) := by
  induction n generalizing i with
  | zero => exact .empty
  | succ n ih =>
    rw [fieldCopyLog]
    exact (iterScope e reach (by omega)).append (ih (i := i+1) (by omega))

end Quic.PacketBuild.ARM64
