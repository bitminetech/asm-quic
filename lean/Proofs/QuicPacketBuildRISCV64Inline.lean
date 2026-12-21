import Proofs.QuicPacketBuildTransfer
import Proofs.QuicPacketBuildRISCV64InlineSites
import Proofs.QuicPacketBuildRISCV64Advance

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Transfer}


open Quic.StreamFrame.Registered (ByteWrite Placed)

variable {i pc : Nat} {base : Bytes}

structure Inline (l : Load .linuxRV) (a : Invocation) (q : Transfer) (base : Bytes)
    (s : RAMMachine) (pc i n : Nat) : Prop where
  active : Active l a s pc a.b.cursor
  sprec : HasWord s 24 a.b.sprec
  filled : Progress a.b q base (bytes a s) i
  remaining : i+n = q.count
  dst : HasWord s 10 (address (q.dst a.b) i)
  src : HasWord s 11 (address (q.src) i)
  count : HasWord s 12 (BitVec.ofNat 64 n)

theorem Inline.small (h : Inline l a q base s pc i n) : n < 2^64 := by
  have := h.filled.room.fit
  have := h.remaining
  omega

theorem Inline.nonzero (h : Inline l a q base s pc i (n+1)) :
    BitVec.ofNat 64 (n+1) ≠ 0 := by
  rw [Ne,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.small]
  simp

variable (j : MoveSite)

def inlineStepLog (b : Buffers) (q : Transfer) (i : Nat) : List Event :=
  [⟨address b.entry (j.off+2),fetchWidth (address b.entry (j.off+2)) (j.off+2),[(.read,address (q.src) i,1)]⟩,
   ⟨address b.entry (j.off+6),fetchWidth (address b.entry (j.off+6)) (j.off+6),[(.write,address (q.dst b) i,1)]⟩,
   ⟨address b.entry (j.off+10),fetchWidth (address b.entry (j.off+10)) (j.off+10),[]⟩,
   ⟨address b.entry (j.off+12),fetchWidth (address b.entry (j.off+12)) (j.off+12),[]⟩,
   ⟨address b.entry (j.off+14),fetchWidth (address b.entry (j.off+14)) (j.off+14),[]⟩,
   ⟨address b.entry (j.off+16),fetchWidth (address b.entry (j.off+16)) (j.off+16),[]⟩]

theorem inlineStepScope (e : Loaded l a) (r : Room a.b q)
    (hi : i < q.count) : Scoped .linuxRV a.b (inlineStepLog j a.b q i) := by
  have g := e.geometry
  have src := r.srcByte g hi
  have dst := r.dstByte g hi
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := (j.off+2))
    (by change (j.off+2) + _ ≤ 520;have := (fw (j.off+2)).2;have : j.off ≤ 372 := (by cases j <;> decide);omega) (fw (j.off+2)).1 (singleAccess
      (x := (.read,address (q.src) i,1)) (show reads .linuxRV a.b (address (q.src) i) 1 from .inl src))) ?_
  refine Scoped.cons (g.observed (d := (j.off+6))
    (by change (j.off+6) + _ ≤ 520;have := (fw (j.off+6)).2;have : j.off ≤ 372 := (by cases j <;> decide);omega) (fw (j.off+6)).1 (singleAccess
      (x := (.write,address (q.dst a.b) i,1)) (show writes .linuxRV a.b (address (q.dst a.b) i) 1 from .inr (.inr (.inl dst))))) ?_
  refine Scoped.cons (g.observed (d := (j.off+10))
    (by change (j.off+10) + _ ≤ 520;have := (fw (j.off+10)).2;have : j.off ≤ 372 := (by cases j <;> decide);omega) (fw (j.off+10)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (j.off+12))
    (by change (j.off+12) + _ ≤ 520;have := (fw (j.off+12)).2;have : j.off ≤ 372 := (by cases j <;> decide);omega) (fw (j.off+12)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (j.off+14))
    (by change (j.off+14) + _ ≤ 520;have := (fw (j.off+14)).2;have : j.off ≤ 372 := (by cases j <;> decide);omega) (fw (j.off+14)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (j.off+16))
    (by change (j.off+16) + _ ≤ 520;have := (fw (j.off+16)).2;have : j.off ≤ 372 := (by cases j <;> decide);omega) (fw (j.off+16)).1 noAccess) ?_
  exact .empty

def gateLog (b : Buffers) : List Event :=
  [⟨address b.entry (j.off+0),fetchWidth (address b.entry (j.off+0)) (j.off+0),[]⟩]

theorem gateScope (e : Loaded l a) : Scoped .linuxRV a.b (gateLog j a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := (j.off+0))
    (by change (j.off+0) + _ ≤ 520;have := (fw (j.off+0)).2;have : j.off ≤ 372 := (by cases j <;> decide);omega) (fw (j.off+0)).1 noAccess) ?_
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
    (eq : i+n = q.count) : Scoped .linuxRV a.b (byteLog j a.b q i n) := by
  induction n generalizing i with
  | zero => exact .empty
  | succ n ih =>
    rw [byteLog]
    exact (inlineStepScope j e r (by omega)).append (ih (i := i+1) (by omega))

end Quic.PacketBuild.RISCV64
