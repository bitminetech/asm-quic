import Proofs.QuicPacketBuildTransfer
import Proofs.QuicPacketBuildARM64InlineSites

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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Transfer}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i pc : Nat} {base : Bytes}

structure Inline (a : Invocation os) (q : Transfer) (base : Bytes)
    (s : Arm64.State) (pc i n : Nat) : Prop where
  active : Active a s pc a.b.cursor
  sprec : reg s 26 = a.b.sprec
  filled : Progress a.b q base (bytes s.mem) i
  remaining : i+n = q.count
  dst : reg s 0 = (address (q.dst a.b) i)
  src : reg s 1 = (address (q.src) i)
  count : reg s 2 = (BitVec.ofNat 64 n)

theorem Inline.small (h : Inline a q base s pc i n) : n < 2^64 := by
  have := h.filled.room.fit
  have := h.remaining
  omega

theorem Inline.nonzero (h : Inline a q base s pc i (n+1)) :
    BitVec.ofNat 64 (n+1) ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.small]
  simp

variable (j : MoveSite)

def inlineStepLog (b : Buffers) (q : Transfer) (i : Nat) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (j.off+4),4,[(.read,address (q.src) i,1)]⟩,
   ⟨b.entry+BitVec.ofNat 64 (j.off+8),4,[(.write,address (q.dst b) i,1)]⟩,
   ⟨b.entry+BitVec.ofNat 64 (j.off+12),4,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (j.off+16),4,[]⟩]

theorem inlineStepScope (e : Loaded l a) (r : Room a.b q)
    (hi : i < q.count) : Scoped os.profile a.b (inlineStepLog j a.b q i) := by
  have g := e.geometry
  have src := r.srcByte g hi
  have dst := r.dstByte g hi
  refine Scoped.cons (g.observed (d := (j.off+4))
    (by rw [size os];cases j <;> decide) (by decide) (singleAccess
      (x := (.read,address (q.src) i,1)) (show reads os.profile a.b (address (q.src) i) 1 from .inl src))) ?_
  refine Scoped.cons (g.observed (d := (j.off+8))
    (by rw [size os];cases j <;> decide) (by decide) (singleAccess
      (x := (.write,address (q.dst a.b) i,1)) (show writes os.profile a.b (address (q.dst a.b) i) 1 from .inr (.inr (.inl dst))))) ?_
  refine Scoped.cons (g.observed (d := (j.off+12))
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := (j.off+16))
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

def gateLog (b : Buffers) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (j.off+0),4,[]⟩]

theorem gateScope (e : Loaded l a) : Scoped os.profile a.b (gateLog j a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := (j.off+0))
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

def byteLog (b : Buffers) (q : Transfer) (i : Nat) : Nat → List Event
  | 0 => []
  | n+1 => inlineStepLog j b q i ++ byteLog b q (i+1) n

theorem byteLogCost (b : Buffers) (q : Transfer) (i n : Nat) :
    (byteLog j b q i n).length ≤ 6*n := by
  induction n generalizing i with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [byteLog,List.length_append]
    have : (inlineStepLog j b q i).length ≤ 6 := by exact Nat.le_of_ble_eq_true rfl
    have := ih (i+1)
    omega

theorem byteLogScope (e : Loaded l a) (r : Room a.b q)
    (eq : i+n = q.count) : Scoped os.profile a.b (byteLog j a.b q i n) := by
  induction n generalizing i with
  | zero => exact .empty
  | succ n ih =>
    rw [byteLog]
    exact (inlineStepScope j e r (by omega)).append (ih (i := i+1) (by omega))

end Quic.PacketBuild.ARM64
