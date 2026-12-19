import Proofs.QuicOnLossTimerX86AddPeriod
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

open Quic.SetLossTimer (deadline latest)
variable {v w : Address}

def sentinelLog (p : Buffers) : List Event :=
  [⟨p.entry + 285, 4, []⟩,
   ⟨p.entry + 289, 2, []⟩]

theorem sentinelScope (e : Loaded load a) :
    Scoped os.profile a.b (sentinelLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 285) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 289) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def capLog (p : Buffers) : List Event :=
  [⟨p.entry + 291, 7, []⟩]

theorem capScope (e : Loaded load a) :
    Scoped os.profile a.b (capLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 291) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem sentinel (e : Loaded load a) (c : Ready a s 285)
    (val : s.regs.rax = v) :
    ∃ z, Runs a (sentinelLog a.b) s z ∧
      SumState a (if v ≠ unset then 298 else 291) v s z := by
  have p := c.here
  let u74 := op4883f8ff s
  have r73 := site73 e p
  have p74 : At a u74 289 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r73
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have cond : Cc.ne.eval u74.flags = decide (v ≠ unset) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rax unset s.flags) = _
    rw [different,val]
  have r := site74 e p74
  let dest := a.b.entry + BitVec.ofNat 64 (if v ≠ unset then 298 else 291)
  let z := {u74 with rip := dest}
  have jump : op7507 u74 = z := by
    unfold op7507 z dest
    rw [cond,p74.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 289#64 + 2 + 7 = a.b.entry + BitVec.ofNat 64 298 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 298 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p74.pc] at r
  refine ⟨z,?_,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,⟨rfl,rfl,rfl,rfl⟩,val⟩
  have path := run.append r
  exact path

theorem cap (e : Loaded load a) (c : Ready a s 291) :
    ∃ z, Runs a (capLog a.b) s z ∧ SumState a 298 latest s z := by
  have p := c.here
  let u76 := op48c7c0feffffff s
  have r75 := site75 e p
  have p76 : At a u76 298 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r75
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  exact ⟨u76,run,⟨⟨p76,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,⟨rfl,rfl,rfl,rfl⟩,rfl⟩

def deadlineLog (a : Invocation os) (q : Space) (w : Address) :=
  if 2^64 ≤ (sentAt a q).toNat + w.toNat then addPeriodLog a.b q ++ capLog a.b
  else if sentAt a q+w ≠ unset then addPeriodLog a.b q ++ sentinelLog a.b
  else (addPeriodLog a.b q ++ sentinelLog a.b) ++ capLog a.b

theorem finishDeadline (e : Loaded load a) (c : Ready a s 275)
    (dur : s.regs.rax = w) (src : wordAt (bytes s.mem) (frameBase a.b) = spaceBase a.b.connection q) :
    ∃ z, Runs a (deadlineLog a q w) s z ∧ Scoped os.profile a.b (deadlineLog a q w) ∧
      SumState a 298 (deadline (sentAt a q) w.toNat) s z := by
  obtain ⟨u,first,sum⟩ := addPeriod (q := q) e c dur src
  have one := addPeriodScope e q
  have two := sentinelScope e
  have three := capScope e
  rw [← deadlineCarry,deadlineLog]
  by_cases high : 2^64 ≤ (sentAt a q).toNat + w.toNat
  · rw [if_pos high] at sum
    rw [if_pos high,if_pos (Or.inl high)]
    obtain ⟨z,run,top⟩ := cap e sum.ready
    exact ⟨z,first.append run,one.append three,top.ready,sum.keeps.trans top.keeps,top.value⟩
  rw [if_neg high] at sum
  rw [if_neg high]
  obtain ⟨v,second,check⟩ := sentinel e sum.ready sum.value
  by_cases valid : sentAt a q+w ≠ unset
  · rw [if_pos valid] at check
    rw [if_pos valid,if_neg (not_or.mpr ⟨high,valid⟩)]
    exact ⟨v,first.append second,one.append two,check.ready,sum.keeps.trans check.keeps,check.value⟩
  · rw [if_neg valid] at check
    rw [if_neg valid,if_pos (Or.inr (Classical.byContradiction valid))]
    obtain ⟨z,run,top⟩ := cap e check.ready
    exact ⟨z,(first.append second).append run,(one.append two).append three,
      top.ready,(sum.keeps.trans check.keeps).trans top.keeps,top.value⟩

end Quic.OnLossTimer.X86_64
