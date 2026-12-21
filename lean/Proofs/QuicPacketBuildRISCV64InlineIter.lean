import Proofs.QuicPacketBuildRISCV64InlineBody
import Proofs.QuicPacketBuildRISCV64MoveUtil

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
variable {i : Nat} {base : Bytes}


variable (j : MoveSite)

theorem inlineByte (e : Loaded l a) (m : Inline l a q base s (j.off+2) i (n+1)) :
    ∃ t, Path engine .linuxRV a.b (inlineStepLog j a.b q i) s t ∧
      Inline l a q base t (nextMove j n) (i+1) n := by
  have g := e.geometry
  have act := m.active
  have eq := m.remaining
  have hit : i < q.count := by omega
  have args : Three s (address (q.dst a.b) i) (address (q.src) i) (BitVec.ofNat 64 (n+1)) := ⟨m.dst,m.src,m.count⟩
  have room := m.filled.room
  have ok : canWrite a.b (address (q.dst a.b) i) 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inr (.inl (room.dstByte g hit)))⟩
  obtain ⟨w,r1,p1,q1,f1,write⟩ := inlineSingle j e act.atSite args (room.srcHit g hit) ok
  obtain ⟨z,r2,p2,q2,f2,m2⟩ := inlineAdvance j e p1 q1
  have keep := f1.chain f2
  have small : n < 2^64 := by have := m.small;omega
  have test : BitVec.ofNat 64 n = 0 ↔ n = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small];rfl
  rw [stepRemaining] at p2
  have eqNext : (if BitVec.ofNat 64 n = 0 then j.off+18 else j.off+2) = nextMove j n := by
    unfold nextMove
    by_cases done : n = 0
    · rw [if_pos (test.mpr done),if_pos done]
    · rw [if_neg (mt test.mp done),if_neg done]
  rw [eqNext] at p2
  have active : Active l a z (nextMove j n) a.b.cursor :=
    ⟨p2,keep.sp act.sp,
    (keep .x25 (by simp [ScratchRegister])).trans act.arena,
    (keep .x21 (by simp [ScratchRegister])).trans act.packet,
    (keep .x9 (by simp [ScratchRegister])).trans act.connection,
    (keep .x19 (by simp [ScratchRegister])).trans act.cursor,
    (keep .x20 (by simp [ScratchRegister])).trans act.output,
    (keep .x18 (by simp [ScratchRegister])).trans act.space⟩

  have next (v : Address) : address v i + 1 = address v (i+1) := by
    rw [address,address,BitVec.ofNat_add,BitVec.add_assoc];rfl
  rw [next,next,stepRemaining] at q2
  refine ⟨z,r1.path.append r2.path,active,
    (keep .x24 (by simp [ScratchRegister])).trans m.sprec,?_,by omega,q2.dst,q2.src,q2.left⟩
  rw [m2]
  exact m.filled.byte g hit write

end Quic.PacketBuild.RISCV64
