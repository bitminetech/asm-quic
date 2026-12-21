import Proofs.QuicFramesOutRISCV64InlineBody
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {i : Nat} {base : Bytes}


theorem inlineByte (e : Loaded l a) (m : Inline l a q base s 732 i (n+1)) :
    ∃ t, Path engine .linuxRV a.b (inlineStepLog a.b q i) s t ∧
      Inline l a q base t 732 (i+1) n := by
  have g := e.geometry
  have act := m.active
  have eq := m.remaining
  have hit : i < sendCount a.b q := by omega
  have args : Three s (address (a.b.atByte (payloadStart a.b q)) i) (address (sourceAt a.b q) i) (BitVec.ofNat 64 (n+1)) := ⟨m.dst,m.src,m.count⟩
  obtain ⟨u,r0,p0,q0,f0,m0⟩ := inlineGate e act.atSite args m.nonzero
  have room := m.filled.room
  have ok : canWrite a.b (address (a.b.atByte (payloadStart a.b q)) i) 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inr (.inl (subinside (room.dst g)
      (inside_offset (subvalid g.wire (room.dst g)) (d := i) (w := 1) hit (by decide)))))⟩
  obtain ⟨w,r1,p1,q1,f1,write⟩ := inlineSingle e p0 q0 (room.srcHit g hit) ok
  obtain ⟨z,r2,p2,q2,f2,m2⟩ := inlineAdvance e p1 q1
  have keep := (f0.chain f1).chain f2
  have active : Active l a z 732 (sizeCursor a.b q) :=
    ⟨p2,keep.sp act.sp,
    (keep .x25 (by simp [ScratchRegister])).trans act.arena,
    (keep .x21 (by simp [ScratchRegister])).trans act.packet,
    (keep .x9 (by simp [ScratchRegister])).trans act.connection,
    (keep .x19 (by simp [ScratchRegister])).trans act.cursor,
    (keep .x20 (by simp [ScratchRegister])).trans act.limit,
    (keep .x23 (by simp [ScratchRegister])).trans act.report,
    (keep .x24 (by simp [ScratchRegister])).trans act.sprec,
    (keep .x18 (by simp [ScratchRegister])).trans act.space,
    (keep .x22 (by simp [ScratchRegister])).trans act.start⟩

  have next (v : Address) : address v i + 1 = address v (i+1) := by
    rw [address,address,BitVec.ofNat_add,BitVec.add_assoc];rfl
  rw [next,next,stepRemaining] at q2
  refine ⟨z,r0.path.append (r1.path.append r2.path),active,?_,by omega,q2.dst,q2.src,q2.left⟩
  rw [m2]
  rw [m0] at write
  exact m.filled.byte g hit write

end Quic.FramesOut.RISCV64
