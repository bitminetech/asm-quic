import Proofs.QuicConnTellARM64Pick
import Proofs.QuicConnTellARM64Decision
import Proofs.QuicConnTellCapacity
import Proofs.QuicConnTellCosts

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}

variable {j : NoticeSite} {m : Bytes} {slots : List (Nat × Address)}

def labelLog (b : Buffers) : NoticeSite → List Event
  | .opened => [⟨b.entry+108,4,[]⟩,⟨b.entry+112,4,[]⟩]
  | .failed => [⟨b.entry+448,4,[]⟩,⟨b.entry+452,4,[]⟩]
  | .closed => [⟨b.entry+536,4,[]⟩,⟨b.entry+540,4,[]⟩]

theorem labelScope (e : Loaded l a) (j : NoticeSite) : Scoped os.profile a.b (labelLog a.b j) := by
  have g := e.geometry
  cases j
  · refine Scoped.cons (g.observed (d := 108) (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 112) (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 448) (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 452) (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 536) (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 540) (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty

theorem labelPath (e : Loaded l a) (act : Active a s (roomFitsPC j)) :
    ∃ t, Path engine os.profile a.b (labelLog a.b j) s t ∧
      Active a t (fillStart j) ∧ bytes t.mem = bytes s.mem ∧
      reg t 0 = j.kind ∧ reg t 1 = (BitVec.ofNat 64 j.size) := by
  cases j
  · let u0 := s
    have p0 : u0.pc = a.b.entry+108 := act.pc
    have r0 := at_inst108 (s := u0) e act.frame act.live p0
    let u1 := inst108 u0
    change Path engine os.profile a.b [⟨a.b.entry+108,4,[]⟩] u0 u1 at r0
    have p1 : u1.pc = a.b.entry+112 := by
      change u0.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst112 (s := u1) e act.frame act.live p1
    let u2 := inst112 u1
    change Path engine os.profile a.b [⟨a.b.entry+112,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+116 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.reserve,
      act.connection,act.live,act.vectors,act.platform⟩,rfl,rfl,rfl⟩
  · let u0 := s
    have p0 : u0.pc = a.b.entry+448 := act.pc
    have r0 := at_inst448 (s := u0) e act.frame act.live p0
    let u1 := inst448 u0
    change Path engine os.profile a.b [⟨a.b.entry+448,4,[]⟩] u0 u1 at r0
    have p1 : u1.pc = a.b.entry+452 := by
      change u0.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst452 (s := u1) e act.frame act.live p1
    let u2 := inst452 u1
    change Path engine os.profile a.b [⟨a.b.entry+452,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+456 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.reserve,
      act.connection,act.live,act.vectors,act.platform⟩,rfl,rfl,rfl⟩
  · let u0 := s
    have p0 : u0.pc = a.b.entry+536 := act.pc
    have r0 := at_inst536 (s := u0) e act.frame act.live p0
    let u1 := inst536 u0
    change Path engine os.profile a.b [⟨a.b.entry+536,4,[]⟩] u0 u1 at r0
    have p1 : u1.pc = a.b.entry+540 := by
      change u0.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have r1 := at_inst540 (s := u1) e act.frame act.live p1
    let u2 := inst540 u1
    change Path engine os.profile a.b [⟨a.b.entry+540,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+544 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.reserve,
      act.connection,act.live,act.vectors,act.platform⟩,rfl,rfl,rfl⟩

def allocateLog (a : Invocation os) (j : NoticeSite) (rest : Children Arm64.State) (count : Nat) :
    List (Observation (actionChildren a rest).Log) :=
  (labelLog a.b j).map Observation.step ++
    appendLog a j rest count j.size ++ (pickLog os.profile a.b j).map Observation.step

theorem allocate (e : Loaded l a) (z : ActionImage a) (rest : Children Arm64.State)
    {count : Nat} (act : Active a s (roomFitsPC j))
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (space : ActionSpace os.profile slots) (ready : ListReady a.b m count j.size) :
    ∃ t, Route engine os.profile a.b (actionChildren a rest) (allocateLog a j rest count) s t ∧
      Active a t (pickEnd j) ∧ reg t 20 = (actionRecord a.b count) ∧
      Installed os.profile a.b (posted a.b m j.kind count j.size) (bytes t.mem) slots ∧
      (actionTrace a j.index count j.size).length ≤ 19 + 4 * (j.size / 8 - 2) := by
  obtain ⟨u,path,active,mem,tag,len⟩ := labelPath e act
  have held : Installed os.profile a.b m (bytes u.mem) slots := by rw [mem];exact bank
  obtain ⟨v,run,back,ok,after,bound,_⟩ := publishAction e z rest active held space ready tag len
  obtain ⟨t,read,done,ptr,final⟩ := pickRecord e back ok after
  exact ⟨t,.append (.append (.block path (labelScope e j)) run) (.block read (pickScope e j)),
    done,ptr,final,bound⟩

theorem allocateCost (a : Invocation os) (j : NoticeSite) (rest : Children Arm64.State) (count : Nat)
    (weight : rest.Log → Nat)
    (bound : (actionTrace a j.index count j.size).length ≤ 19 + 4 * (j.size / 8 - 2)) :
    cost (Sum.elim List.length weight) (allocateLog a j rest count) ≤ 132 := by
  unfold allocateLog
  erw [costAppend,costAppend,costSteps,costSteps]
  have h := appendCost a j rest count j.size weight bound
  have x : (labelLog a.b j).length = 2 := by cases j <;> rfl
  have y : (pickLog os.profile a.b j).length ≤ 5 := by cases j <;> exact Nat.le_succ 4
  have n : j.size ≤ 216 := by cases j <;> decide
  omega

end Quic.ConnTell.ARM64
