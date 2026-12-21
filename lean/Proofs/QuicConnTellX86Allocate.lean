import Proofs.QuicConnTellX86Pick
import Proofs.QuicConnTellX86Decision
import Proofs.QuicConnTellCapacity
import Proofs.QuicConnTellCosts

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}

variable {j : NoticeSite} {m : Bytes} {slots : List (Nat × Address)}

def labelLog (b : Buffers) : NoticeSite → List Event
  | .opened => [⟨b.entry+101,5,[]⟩,⟨b.entry+106,5,[]⟩]
  | .failed => [⟨b.entry+476,5,[]⟩,⟨b.entry+481,5,[]⟩]
  | .closed => [⟨b.entry+571,5,[]⟩,⟨b.entry+576,5,[]⟩]

theorem labelScope (e : Loaded l a) (j : NoticeSite) : Scoped os.profile a.b (labelLog a.b j) := by
  have g := e.geometry
  cases j
  · refine Scoped.cons (g.observed (d := 101) (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 106) (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 476) (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 481) (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 571) (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 576) (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty

theorem labelPath (e : Loaded l a) (act : Active a s (roomFitsPC j)) :
    ∃ t, Path engine os.profile a.b (labelLog a.b j) s t ∧
      Active a t (fillStart j) ∧ bytes t.mem = bytes s.mem ∧
      t.regs.rdi = j.kind ∧ t.regs.rsi = (BitVec.ofNat 64 j.size) := by
  cases j
  · let u0 := s
    have p0 : u0.rip = a.b.entry+101 := act.pc
    have r0 := at_inst101 (s := u0) e act.frame act.live p0
    let u1 := inst101 u0
    change Path engine os.profile a.b [⟨u0.rip,5,[]⟩] u0 u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+106 := by
      change u0.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst106 (s := u1) e act.frame act.live p1
    let u2 := inst106 u1
    change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+111 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.reserve,
      act.connection,act.live,act.direction,act.ambient⟩,rfl,rfl,rfl⟩
  · let u0 := s
    have p0 : u0.rip = a.b.entry+476 := act.pc
    have r0 := at_inst476 (s := u0) e act.frame act.live p0
    let u1 := inst476 u0
    change Path engine os.profile a.b [⟨u0.rip,5,[]⟩] u0 u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+481 := by
      change u0.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst481 (s := u1) e act.frame act.live p1
    let u2 := inst481 u1
    change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+486 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.reserve,
      act.connection,act.live,act.direction,act.ambient⟩,rfl,rfl,rfl⟩
  · let u0 := s
    have p0 : u0.rip = a.b.entry+571 := act.pc
    have r0 := at_inst571 (s := u0) e act.frame act.live p0
    let u1 := inst571 u0
    change Path engine os.profile a.b [⟨u0.rip,5,[]⟩] u0 u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+576 := by
      change u0.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst576 (s := u1) e act.frame act.live p1
    let u2 := inst576 u1
    change Path engine os.profile a.b [⟨u1.rip,5,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+581 := by
      change u1.rip+5 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.reserve,
      act.connection,act.live,act.direction,act.ambient⟩,rfl,rfl,rfl⟩

def allocateLog (a : Invocation os) (j : NoticeSite) (rest : Children Cpu) (count : Nat) :
    List (Observation (actionChildren a rest).Log) :=
  (labelLog a.b j).map Observation.step ++
    appendLog a j rest count j.size ++ (pickLog os.profile a.b j).map Observation.step

theorem allocate (e : Loaded l a) (z : ActionImage a) (rest : Children Cpu)
    {count : Nat} (act : Active a s (roomFitsPC j))
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (space : ActionSpace os.profile slots) (ready : ListReady a.b m count j.size) :
    ∃ t, Route engine os.profile a.b (actionChildren a rest) (allocateLog a j rest count) s t ∧
      Active a t (pickEnd j) ∧ t.regs.rbp = (actionRecord a.b count) ∧
      Installed os.profile a.b (posted a.b m j.kind count j.size) (bytes t.mem) slots ∧
      (actionTrace a j.index count j.size).length ≤ 19 + 4 * (j.size / 8 - 2) := by
  obtain ⟨u,path,active,mem,tag,len⟩ := labelPath e act
  have held : Installed os.profile a.b m (bytes u.mem) slots := by rw [mem];exact bank
  obtain ⟨v,run,back,ok,after,bound,_⟩ := publishAction e z rest active held space ready tag len
  obtain ⟨t,read,done,ptr,final⟩ := pickRecord e back ok after
  exact ⟨t,.append (.append (.block path (labelScope e j)) run) (.block read (pickScope e j)),
    done,ptr,final,bound⟩

theorem allocateCost (a : Invocation os) (j : NoticeSite) (rest : Children Cpu) (count : Nat)
    (weight : rest.Log → Nat)
    (bound : (actionTrace a j.index count j.size).length ≤ 19 + 4 * (j.size / 8 - 2)) :
    cost (Sum.elim List.length weight) (allocateLog a j rest count) ≤ 132 := by
  unfold allocateLog
  erw [costAppend,costAppend,costSteps,costSteps]
  have h := appendCost a j rest count j.size weight bound
  have x : (labelLog a.b j).length = 2 := by cases j <;> rfl
  have y : (pickLog os.profile a.b j).length ≤ 5 := by cases j <;> exact Nat.le_refl _
  have n : j.size ≤ 216 := by cases j <;> decide
  omega

end Quic.ConnTell.X86_64
