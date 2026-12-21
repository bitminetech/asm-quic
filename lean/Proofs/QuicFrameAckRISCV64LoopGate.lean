import Proofs.QuicFrameAckRISCV64PairParsed
import Proofs.QuicFrameAckRISCV64Loop
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64PairSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def loopGateLog (b : Buffers) : List Event :=
  [⟨address b.entry 262,fetchWidth (address b.entry 262) 262,[]⟩]

theorem loopGateScope (e : Loaded l a) : Scoped .linuxRV a.b (loopGateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 262)
    (by change 262 + _ ≤ 536;have := (fw 262).2;omega) (fw 262).1 noAccess) ?_
  exact .empty

structure Gate (l : Load .linuxRV) (a : Invocation) (x : Packet) (delay count prior : Nat)
    (rs : List Range) (wire : Wire) (s : RAMMachine) : Prop where
  live : Active l a x.q s (if count = 0 then 398 else 266)
  bank : Working .linuxRV a.b (bytes a a.initial) (bytes a s)
    (loopSlots a count prior rs.length) (rows rs ++ retained x delay)
  segment : Segment a.b (bytes a a.initial) (pointer a.b x wire) (packetEnd a.b) wire
  cursor : HasWord s 18 (pointer a.b x wire)
  stop : HasWord s 19 (packetEnd a.b)
  num : HasWord s 22 (BitVec.ofNat 64 count)
  low : HasWord s 23 (BitVec.ofNat 64 prior)
  index : HasWord s 24 (BitVec.ofNat 64 rs.length)
  bounded : count < 2^62
  ordered : Prefix x.wire.length x.nextPN.toNat prior rs wire

theorem loopSlotAway (a : Invocation) (count prior index : Nat) :
    ∀ j ∈ (loopSlots a count prior index).map Prod.fst, 168 ≤ j ∨ j+8 ≤ 112 := by
  intro j hj
  simp [loopSlots,held,saved] at hj
  omega

variable {x : Packet} {delay count prior : Nat} {rs : List Range} {wire : Wire} {u0 : RAMMachine}

theorem loopGate (e : Loaded l a) (h : Loop l a x delay count prior rs wire u0) :
    ∃ t, Path engine .linuxRV a.b (loopGateLog a.b) u0 t ∧ Gate l a x delay count prior rs wire t := by
  have act := h.live
  have cap := h.bounded
  have nz : (BitVec.ofNat 64 count = 0) ↔ count = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have br := one_branch e act.atSite (lhs := 22) (rhs := 0) (target := 398) (by decide +kernel)
    (inst262 u0 (e.controls _ act.atSite.frame).2.2) .eq 136 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) h.num rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,nz] at br
  by_cases zero : count = 0
  · rw [if_pos zero,if_pos zero] at br
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 262 u0 (address l.actualEntry 398)
    have path := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 262,
      fetchWidth (address l.actualEntry 262) 262,[]⟩] u0 t at path
    rw [← e.located.entry] at path
    refine ⟨t,path,?_,h.bank,h.segment,h.cursor.jump,h.stop.jump,h.num.jump,h.low.jump,h.index.jump,h.bounded,h.ordered⟩
    rw [if_pos zero]
    refine ⟨pc,?_,?_,?_,?_,?_,?_⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      iterate 0 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
  · rw [if_neg zero,if_neg zero] at br
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 262 u0
    have path := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 262,
      fetchWidth (address l.actualEntry 262) 262,[]⟩] u0 t at path
    rw [← e.located.entry] at path
    refine ⟨t,path,?_,h.bank,h.segment,h.cursor.skip,h.stop.skip,h.num.skip,h.low.skip,h.index.skip,h.bounded,h.ordered⟩
    rw [if_neg zero]
    refine ⟨pc,?_,?_,?_,?_,?_,?_⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      iterate 0 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges

end Quic.FrameAck.RISCV64
