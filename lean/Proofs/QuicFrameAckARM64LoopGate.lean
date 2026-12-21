import Proofs.QuicFrameAckARM64PairParsed
import Proofs.QuicFrameAckARM64Loop
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64PairSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def loopGateLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+320,4,[]⟩]

theorem loopGateScope (e : Loaded l a) : Scoped os.profile a.b (loopGateLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 320)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Gate (a : Invocation os) (x : Packet) (delay count prior : Nat)
    (rs : List Range) (wire : Wire) (s : Arm64.State) : Prop where
  live : Active a x.q s (if count = 0 then 496 else 324)
  bank : Working os.profile a.b (bytes a.initial.mem) (bytes s.mem)
    (loopSlots a count prior rs.length) (rows rs ++ retained x delay)
  segment : Segment a.b (bytes a.initial.mem) (pointer a.b x wire) (packetEnd a.b) wire
  cursor : reg s 20 = pointer a.b x wire
  stop : reg s 21 = packetEnd a.b
  num : reg s 24 = BitVec.ofNat 64 count
  low : reg s 25 = BitVec.ofNat 64 prior
  index : reg s 26 = BitVec.ofNat 64 rs.length
  bounded : count < 2^62
  ordered : Prefix x.wire.length x.nextPN.toNat prior rs wire

theorem loopSlotAway (a : Invocation os) (count prior index : Nat) :
    ∀ j ∈ (loopSlots a count prior index).map Prod.fst, 152 ≤ j ∨ j+8 ≤ 96 := by
  intro j hj
  simp [loopSlots,held,saved] at hj
  omega

variable {x : Packet} {delay count prior : Nat} {rs : List Range} {wire : Wire} {u0 : Arm64.State}

theorem loopGate (e : Loaded l a) (h : Loop a x delay count prior rs wire u0) :
    ∃ t, Path engine os.profile a.b (loopGateLog os a.b) u0 t ∧ Gate a x delay count prior rs wire t := by
  have act := h.live
  have cap := h.bounded
  have nz : (BitVec.ofNat 64 count = 0) ↔ count = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := act.pc
  have r0 := at_inst320 (s := u0) e act.frame act.live p0
  simp only [inst320,h.num,nz] at r0
  by_cases zero : count = 0
  · rw [if_pos zero] at r0
    have tgt : u0.pc+176 = a.b.entry+496 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r0
    refine ⟨_,r0,?_,h.bank,h.segment,h.cursor,h.stop,h.num,h.low,h.index,h.bounded,h.ordered⟩
    rw [if_pos zero]
    exact ⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩
  · rw [if_neg zero] at r0
    have tgt : u0.pc+4 = a.b.entry+324 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r0
    refine ⟨_,r0,?_,h.bank,h.segment,h.cursor,h.stop,h.num,h.low,h.index,h.bounded,h.ordered⟩
    rw [if_neg zero]
    exact ⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.ranges,act.live,act.vectors,act.platform⟩

end Quic.FrameAck.ARM64
