import Proofs.QuicConnTellRISCV64Pick
import Proofs.QuicConnTellRISCV64Decision
import Proofs.QuicConnTellCapacity
import Proofs.QuicConnTellCosts

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

variable {j : NoticeSite} {m : Bytes} {slots : List (Nat × Address)}

def labelLog (b : Buffers) : NoticeSite → List Event
  | .opened => [⟨address b.entry 88,fetchWidth (address b.entry 88) 88,[]⟩,
    ⟨address b.entry 90,fetchWidth (address b.entry 90) 90,[]⟩]
  | .failed => [⟨address b.entry 370,fetchWidth (address b.entry 370) 370,[]⟩,
    ⟨address b.entry 372,fetchWidth (address b.entry 372) 372,[]⟩]
  | .closed => [⟨address b.entry 428,fetchWidth (address b.entry 428) 428,[]⟩,
    ⟨address b.entry 430,fetchWidth (address b.entry 430) 430,[]⟩]

theorem labelScope (e : Loaded l a) (j : NoticeSite) : Scoped .linuxRV a.b (labelLog a.b j) := by
  have g := e.geometry
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧ fetchWidth (address a.b.entry d) d ≤ 4 := by
    unfold fetchWidth;split <;> decide
  cases j
  · refine Scoped.cons (g.observed (d := 88) (by change 88 + _ ≤ 536;have := (fw 88).2;omega) (fw 88).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 90) (by change 90 + _ ≤ 536;have := (fw 90).2;omega) (fw 90).1 noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 370) (by change 370 + _ ≤ 536;have := (fw 370).2;omega) (fw 370).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 372) (by change 372 + _ ≤ 536;have := (fw 372).2;omega) (fw 372).1 noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 428) (by change 428 + _ ≤ 536;have := (fw 428).2;omega) (fw 428).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 430) (by change 430 + _ ≤ 536;have := (fw 430).2;omega) (fw 430).1 noAccess) ?_
    exact .empty

theorem labelPath (e : Loaded l a) (act : Active l a s (roomFitsPC j)) :
    ∃ t, Path engine .linuxRV a.b (labelLog a.b j) s t ∧
      Active l a t (fillStart j) ∧ bytes a t = bytes a s ∧
      HasWord t 10 j.kind ∧ HasWord t 11 (BitVec.ofNat 64 j.size) := by
  cases j
  · let u0 := s
    have p0 := act.atSite
    obtain ⟨mv0,p1⟩ := one_addi e (off := 88) p0 (src := 0) (dst := 10) (by decide +kernel)
      (inst88 u0 (e.controls _ p0.frame).2.1)
      (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 3 rfl
    let u1 := regStep l.actualEntry 88 u0 10 (3)
    change At (a := a) l u1 90 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 88,
      fetchWidth (address l.actualEntry 88) 88,[]⟩] u0 u1 at r0
    rw [← e.located.entry] at r0
    have h1 : HasWord u1 10 (3) := word_set (validReg _ (by decide)) _
    obtain ⟨mv1,p2⟩ := one_addi e (off := 90) p1 (src := 0) (dst := 11) (by decide +kernel)
      (inst90 u1 (e.controls _ p1.frame).2.2)
      (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 216 rfl
    let u2 := regStep l.actualEntry 90 u1 11 (216)
    change At (a := a) l u2 94 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 90,
      fetchWidth (address l.actualEntry 90) 90,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h2 : HasWord u2 11 (216) := word_set (validReg _ (by decide)) _
    refine ⟨u2,r0.append r1,⟨p2,?_,?_,?_,?_,?_⟩,rfl,h1.regKeep (by decide),h2⟩
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    all_goals first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection
  · let u0 := s
    have p0 := act.atSite
    obtain ⟨mv0,p1⟩ := one_addi e (off := 370) p0 (src := 0) (dst := 10) (by decide +kernel)
      (inst370 u0 (e.controls _ p0.frame).2.1)
      (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 4 rfl
    let u1 := regStep l.actualEntry 370 u0 10 (4)
    change At (a := a) l u1 372 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 370,
      fetchWidth (address l.actualEntry 370) 370,[]⟩] u0 u1 at r0
    rw [← e.located.entry] at r0
    have h1 : HasWord u1 10 (4) := word_set (validReg _ (by decide)) _
    obtain ⟨mv1,p2⟩ := one_addi e (off := 372) p1 (src := 0) (dst := 11) (by decide +kernel)
      (inst372 u1 (e.controls _ p1.frame).2.2)
      (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 48 rfl
    let u2 := regStep l.actualEntry 372 u1 11 (48)
    change At (a := a) l u2 376 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 372,
      fetchWidth (address l.actualEntry 372) 372,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h2 : HasWord u2 11 (48) := word_set (validReg _ (by decide)) _
    refine ⟨u2,r0.append r1,⟨p2,?_,?_,?_,?_,?_⟩,rfl,h1.regKeep (by decide),h2⟩
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    all_goals first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection
  · let u0 := s
    have p0 := act.atSite
    obtain ⟨mv0,p1⟩ := one_addi e (off := 428) p0 (src := 0) (dst := 10) (by decide +kernel)
      (inst428 u0 (e.controls _ p0.frame).2.1)
      (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 5 rfl
    let u1 := regStep l.actualEntry 428 u0 10 (5)
    change At (a := a) l u1 430 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 428,
      fetchWidth (address l.actualEntry 428) 428,[]⟩] u0 u1 at r0
    rw [← e.located.entry] at r0
    have h1 : HasWord u1 10 (5) := word_set (validReg _ (by decide)) _
    obtain ⟨mv1,p2⟩ := one_addi e (off := 430) p1 (src := 0) (dst := 11) (by decide +kernel)
      (inst430 u1 (e.controls _ p1.frame).2.2)
      (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 48 rfl
    let u2 := regStep l.actualEntry 430 u1 11 (48)
    change At (a := a) l u2 434 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 430,
      fetchWidth (address l.actualEntry 430) 430,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h2 : HasWord u2 11 (48) := word_set (validReg _ (by decide)) _
    refine ⟨u2,r0.append r1,⟨p2,?_,?_,?_,?_,?_⟩,rfl,h1.regKeep (by decide),h2⟩
    all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
    all_goals first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection

def allocateLog (a : Invocation) (j : NoticeSite) (rest : Children RAMMachine) (count : Nat) :
    List (Observation (actionChildren a rest).Log) :=
  (labelLog a.b j).map Observation.step ++
    appendLog a j rest count j.size ++ (pickLog a.b j).map Observation.step

theorem allocate (e : Loaded l a) (z : ActionImage a) (rest : Children RAMMachine)
    {count : Nat} (act : Active l a s (roomFitsPC j))
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (space : ActionSpace .linuxRV slots) (ready : ListReady a.b m count j.size) :
    ∃ t, Route engine .linuxRV a.b (actionChildren a rest) (allocateLog a j rest count) s t ∧
      Active l a t (pickEnd j) ∧ HasWord t 18 (actionRecord a.b count) ∧
      Installed .linuxRV a.b (posted a.b m j.kind count j.size) (bytes a t) slots ∧
      (actionTrace a j.index count j.size).length ≤ 19 + 4 * (j.size / 8 - 2) := by
  obtain ⟨u,path,active,mem,tag,len⟩ := labelPath e act
  have held : Installed .linuxRV a.b m (bytes a u) slots := by rw [mem];exact bank
  obtain ⟨v,run,back,ok,after,bound,_⟩ := publishAction e z rest active held space ready tag len
  obtain ⟨t,read,done,ptr,final⟩ := pickRecord e back ok after
  exact ⟨t,.append (.append (.block path (labelScope e j)) run) (.block read (pickScope e j)),
    done,ptr,final,bound⟩

theorem allocateCost (a : Invocation) (j : NoticeSite) (rest : Children RAMMachine) (count : Nat)
    (weight : rest.Log → Nat)
    (bound : (actionTrace a j.index count j.size).length ≤ 19 + 4 * (j.size / 8 - 2)) :
    cost (Sum.elim List.length weight) (allocateLog a j rest count) ≤ 132 := by
  unfold allocateLog
  erw [costAppend,costAppend,costSteps,costSteps]
  have h := appendCost a j rest count j.size weight bound
  have x : (labelLog a.b j).length = 2 := by cases j <;> rfl
  have y : (pickLog a.b j).length ≤ 5 := by cases j <;> exact Nat.le_succ 4
  have n : j.size ≤ 216 := by cases j <;> decide
  omega

end Quic.ConnTell.RISCV64
