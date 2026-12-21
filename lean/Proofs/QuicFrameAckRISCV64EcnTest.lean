import Proofs.QuicFrameAckRISCV64Reject
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64EcnSites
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

def ecnTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 398,fetchWidth (address b.entry 398) 398,[(.read,workAt b 96,8)]⟩,
   ⟨address b.entry 402,fetchWidth (address b.entry 402) 402,[]⟩,
   ⟨address b.entry 404,fetchWidth (address b.entry 404) 404,[]⟩]

theorem ecnTestScope (e : Loaded l a) : Scoped .linuxRV a.b (ecnTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 398)
    (by change 398 + _ ≤ 536;have := (fw 398).2;omega) (fw 398).1 (singleAccess
      (x := (.read,workAt a.b 96,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 96) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 402)
    (by change 402 + _ ≤ 536;have := (fw 402).2;omega) (fw 402).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 404)
    (by change 404 + _ ≤ 536;have := (fw 404).2;omega) (fw 404).1 noAccess) ?_
  exact .empty

theorem ecnTest (e : Loaded l a) {x : Packet} {delay prior : Nat}
    {rs : List Range} {wire : Wire} {u0 : RAMMachine}
    (kind : x.q.kind = 2 ∨ x.q.kind = 3) (h : Gate l a x delay 0 prior rs wire u0) :
    ∃ t, Path engine .linuxRV a.b (ecnTestLog a.b) u0 t ∧
      Active l a x.q t (if x.ecn then 408 else 438) ∧
      bytes a t = bytes a u0 ∧
      HasWord t 18 (pointer a.b x wire) ∧
      HasWord t 19 (packetEnd a.b) ∧
      HasWord t 24 (BitVec.ofNat 64 rs.length) := by
  have g := e.geometry
  have act : Active l a x.q u0 398 := h.live
  have top : wordAt (bytes a u0) (workAt a.b 96) = x.q.kind := h.bank.work.value 96 x.q.kind (by simp [retained])
  have p0 := act.atSite
  have work := act.work
  have rd : canRead a.b (workAt a.b 96) 8 :=
    ⟨by decide,g.workAligned (d := 96) (by decide) (by decide),(.inr (.inr (.inr (.inl (g.workHit (d := 96) (by decide) (by decide))))))⟩
  have load : mappedBytes (mapping a u0) (workAt a.b 96) 8 = x.q.kind :=
    (mappedWord (g.workFit (d := 96) (by decide)) rfl).trans top
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 26) (dst := 5) (by decide +kernel)
    (inst398 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ work 96 rfl (workAt a.b 96) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [load] at mv0 p1
  let u1 := regStep l.actualEntry 398 u0 5 x.q.kind
  change At (a := a) l u1 402 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 398,
    fetchWidth (address l.actualEntry 398) 398,[(.read,reg u0 .x26+96,8)]⟩] u0 u1 at r0
  have loc : reg u0 .x26 = a.b.work := by
    have eq : u0.regs.get? .x26 = some a.b.work := work
    simp [reg,eq]
  rw [← e.located.entry,loc] at r0
  have h1 : HasWord u1 5 x.q.kind := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 6) (by decide +kernel)
    (inst402 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 3 rfl
  let u2 := regStep l.actualEntry 402 u1 6 (3)
  change At (a := a) l u2 404 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 402,
    fetchWidth (address l.actualEntry 402) 402,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 (3) := word_set (validReg _ (by decide)) _
  have a1 : HasWord u2 5 x.q.kind := h1.regKeep (by decide)
  have br := one_branch e p2 (lhs := 5) (rhs := 6) (target := 438) (by decide +kernel)
    (inst404 u2 (e.controls _ p2.frame).2.2) .ne 34 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) a1 h2 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  simp only [Packet.ecn,beq_iff_eq]
  by_cases take : x.q.kind ≠ 3
  · rw [if_pos take,if_pos take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 404 u2 (address l.actualEntry 438)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 404,
      fetchWidth (address l.actualEntry 404) 404,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact h.cursor
    · exact h.stop
    · exact h.index
  · rw [if_neg take,if_neg take] at br
    rw [if_pos (Decidable.byContradiction take)]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 404 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 404,
      fetchWidth (address l.actualEntry 404) 404,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,?_,?_,?_⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact h.cursor
    · exact h.stop
    · exact h.index


end Quic.FrameAck.RISCV64
