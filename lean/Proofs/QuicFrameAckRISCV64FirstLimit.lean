import Proofs.QuicFrameAckRISCV64ThroughFirst
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64FirstSites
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

def firstLimitLog (b : Buffers) : List Event :=
  [⟨address b.entry 238,fetchWidth (address b.entry 238) 238,[]⟩,
   ⟨address b.entry 240,fetchWidth (address b.entry 240) 240,[(.read,workAt b 64,8)]⟩,
   ⟨address b.entry 244,fetchWidth (address b.entry 244) 244,[]⟩]

theorem firstLimitScope (e : Loaded l a) : Scoped .linuxRV a.b (firstLimitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 238)
    (by change 238 + _ ≤ 536;have := (fw 238).2;omega) (fw 238).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by change 240 + _ ≤ 536;have := (fw 240).2;omega) (fw 240).1 (singleAccess
      (x := (.read,workAt a.b 64,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 64) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 244)
    (by change 244 + _ ≤ 536;have := (fw 244).2;omega) (fw 244).1 noAccess) ?_
  exact .empty

theorem firstLimit (e : Loaded l a) {q : Input} {u0 : RAMMachine}
    {cur last largest first count : Address}
    (act : Active l a q u0 238)
    (top : wordAt (bytes a u0) (workAt a.b 64) = largest)
    (cursor : HasWord u0 10 (cur)) (val : HasWord u0 11 (first))
    (stop : HasWord u0 19 (last)) (num : HasWord u0 22 (count)) :
    ∃ t, Path engine .linuxRV a.b (firstLimitLog a.b) u0 t ∧
      Active l a q t (if largest.toNat < first.toNat then 476 else 248) ∧
      bytes a t = bytes a u0 ∧
      HasWord t 18 (cur) ∧ HasWord t 19 (last) ∧
      HasWord t 22 (count) ∧
      HasWord t 5 (largest) ∧ HasWord t 11 (first) := by
  have g := e.geometry
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 10) (dst := 18) (by decide +kernel)
    (inst238 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl cursor rfl
  rw [show (0 : Address) + (cur) = cur by simp] at mv0 p1
  let u1 := regStep l.actualEntry 238 u0 18 (cur)
  change At (a := a) l u1 240 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 238,
    fetchWidth (address l.actualEntry 238) 238,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 18 (cur) := word_set (validReg _ (by decide)) _
  have work : HasWord u1 26 a.b.work := act.work.regKeep (by decide)
  have rd : canRead a.b (workAt a.b 64) 8 :=
    ⟨by decide,g.workAligned (d := 64) (by decide) (by decide),(.inr (.inr (.inr (.inl (g.workHit (d := 64) (by decide) (by decide))))))⟩
  have load : mappedBytes (mapping a u1) (workAt a.b 64) 8 = largest :=
    (mappedWord (g.workFit (d := 64) (by decide)) rfl).trans top
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 26) (dst := 5) (by decide +kernel)
    (inst240 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ work 64 rfl (workAt a.b 64) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [load] at mv1 p2
  let u2 := regStep l.actualEntry 240 u1 5 largest
  change At (a := a) l u2 244 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 240,
    fetchWidth (address l.actualEntry 240) 240,[(.read,reg u1 .x26+64,8)]⟩] u1 u2 at r1
  have loc : reg u1 .x26 = a.b.work := by
    have eq : u1.regs.get? .x26 = some a.b.work := work
    simp [reg,eq]
  rw [← e.located.entry,loc] at r1
  have h2 : HasWord u2 5 largest := word_set (validReg _ (by decide)) _
  have a1 : HasWord u2 11 first := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact val
  have save : HasWord u2 18 cur := h1.regKeep (by decide)
  have br := one_bltu e p2 (lhs := 5) (rhs := 11) (target := 476) (by decide +kernel)
    (inst244 u2 (e.controls _ p2.frame).2.2) 232 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h2 a1 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [decide_eq_true_eq] at br
  by_cases take : largest.toNat < first.toNat
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 244 u2 (address l.actualEntry 476)
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 244,
      fetchWidth (address l.actualEntry 244) 244,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,save.jump,?_,?_,h2.jump,a1.jump⟩
    all_goals
      apply jump_keeps _ (by decide) (by decide)
      iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact stop
    · exact num
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 244 u2
    have r2 := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 244,
      fetchWidth (address l.actualEntry 244) 244,[]⟩] u2 t at r2
    rw [← e.located.entry] at r2
    refine ⟨t,r0.append (r1.append (r2)),⟨pc,?_,?_,?_,?_,?_,?_⟩,rfl,save.skip,?_,?_,h2.skip,a1.skip⟩
    all_goals
      apply skip_keeps _ (by decide) (by decide)
      iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
    · exact stop
    · exact num

end Quic.FrameAck.RISCV64
