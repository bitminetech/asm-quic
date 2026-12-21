import Proofs.QuicFrameAckRISCV64EcnCall
import Proofs.QuicFrameAckRISCV64EcnSites

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Baseline (Region Equal)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.Lookup (atByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000


open Quic.Slot.Registered (Obs)

variable {l : Load .linuxRV} {a : Invocation}

def ecnCheck (b : Buffers) : List Quic.HeapFree.Registered.Event :=
  [⟨address b.entry 430,fetchWidth (address b.entry 430) 430,[]⟩]

theorem ecnCheckScope (e : Loaded l a) : Scoped .linuxRV a.b (ecnCheck a.b) := by
  have fw : 0 < fetchWidth (address a.b.entry 430) 430 ∧ fetchWidth (address a.b.entry 430) 430 ≤ 4 := by
    unfold fetchWidth;split <;> decide
  exact Scoped.cons (e.geometry.observed (d := 430) (by change 430+_ ≤ 536;omega) fw.1 noAccess) .empty

theorem checkEcn (e : Loaded l a) {s : RAMMachine} {q : Input} {status savedIndex : Address}
    (act : Active l a q s 430)
    (code : s.regs.get? .x10 = some status)
    (idx : HasWord s 24 savedIndex) :
    ∃ t, Path engine .linuxRV a.b (ecnCheck a.b) s t ∧
      Active l a q t (if status = 0 then 432 else 490) ∧
      bytes a t = bytes a s ∧ HasWord t 24 savedIndex := by
  have br := one_branch e act.atSite (lhs := 10) (rhs := 0) (target := 490) (by decide +kernel)
    (inst430 s (e.controls _ act.atSite.frame).2.1) .ne 60 status 0
    (.inr (validReg _ (by decide))) (.inl rfl) code rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  by_cases zero : status = 0
  · rw [if_neg (fun bad => bad zero),if_neg (fun bad => bad zero)] at br
    rw [if_pos zero]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 430 s
    have path := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 430,
      fetchWidth (address l.actualEntry 430) 430,[]⟩] s t at path
    rw [← e.located.entry] at path
    refine ⟨t,path,⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact idx
  · rw [if_pos zero,if_pos zero] at br
    rw [if_neg zero]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 430 s (address l.actualEntry 490)
    have path := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 430,
      fetchWidth (address l.actualEntry 430) 430,[]⟩] s t at path
    rw [← e.located.entry] at path
    refine ⟨t,path,⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact idx

end Quic.FrameAck.RISCV64
