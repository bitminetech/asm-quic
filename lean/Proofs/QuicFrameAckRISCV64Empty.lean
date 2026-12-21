import Proofs.QuicFrameAckRISCV64Tests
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

def firstEmptyLog (b : Buffers) : List Event :=
  [⟨address b.entry 230,fetchWidth (address b.entry 230) 230,[]⟩,
   ⟨address b.entry 232,fetchWidth (address b.entry 232) 232,[]⟩]

theorem firstEmptyScope (e : Loaded l a) : Scoped .linuxRV a.b (firstEmptyLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 230)
    (by change 230 + _ ≤ 536;have := (fw 230).2;omega) (fw 230).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 232)
    (by change 232 + _ ≤ 536;have := (fw 232).2;omega) (fw 232).1 noAccess) ?_
  exact .empty

theorem firstEmpty (e : Loaded l a) {q : Input} {u0 : RAMMachine}
    (act : Active l a q u0 230) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      ((firstEmptyLog a.b ++ firstPointerLog a.b).map Observation.step) u0 t ∧
      Active l a q t 490 ∧ bytes a t = bytes a u0 := by
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 10) (by decide +kernel)
    (inst230 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u1 := regStep l.actualEntry 230 u0 10 (0)
  change At (a := a) l u1 232 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 230,
    fetchWidth (address l.actualEntry 230) 230,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (0) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 11) (by decide +kernel)
    (inst232 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u2 := regStep l.actualEntry 232 u1 11 (0)
  change At (a := a) l u2 234 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 232,
    fetchWidth (address l.actualEntry 232) 232,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 11 (0) := word_set (validReg _ (by decide)) _
  have ready : Active l a q u2 234 := by
    refine ⟨p2,?_,?_,?_,?_,?_,?_⟩
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
  obtain ⟨t,check,done,same,_⟩ := firstPointer e ready (value := 0) (show HasWord u2 10 0 from h1.regKeep (by decide))
  rw [if_pos rfl] at done
  have path : Path engine .linuxRV a.b (firstEmptyLog a.b) u0 u2 := r0.append (r1)
  exact ⟨t,.block (path.append check) ((firstEmptyScope e).append (firstPointerScope e)),done,same⟩

def extraEmptyLog (b : Buffers) : List Event :=
  [⟨address b.entry 340,fetchWidth (address b.entry 340) 340,[]⟩]

theorem extraEmptyScope (e : Loaded l a) : Scoped .linuxRV a.b (extraEmptyLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 340)
    (by change 340 + _ ≤ 536;have := (fw 340).2;omega) (fw 340).1 noAccess) ?_
  exact .empty

theorem extraEmpty (e : Loaded l a) {q : Input} {u0 : RAMMachine}
    (act : Active l a q u0 340) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      ((extraEmptyLog a.b ++ extraPointerLog a.b).map Observation.step) u0 t ∧
      Active l a q t 490 ∧ bytes a t = bytes a u0 := by
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 10) (by decide +kernel)
    (inst340 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u1 := regStep l.actualEntry 340 u0 10 (0)
  change At (a := a) l u1 342 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 340,
    fetchWidth (address l.actualEntry 340) 340,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (0) := word_set (validReg _ (by decide)) _
  have ready : Active l a q u1 342 := by
    refine ⟨p1,?_,?_,?_,?_,?_,?_⟩
    all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
    · exact act.sp
    · exact act.arena
    · exact act.work
    · exact act.space
    · exact act.connection
    · exact act.ranges
  obtain ⟨t,check,done,same,_⟩ := extraPointer e ready (value := 0) h1
  rw [if_pos rfl] at done
  have path : Path engine .linuxRV a.b (extraEmptyLog a.b) u0 u1 := r0
  exact ⟨t,.block (path.append check) ((extraEmptyScope e).append (extraPointerScope e)),done,same⟩

end Quic.FrameAck.RISCV64
