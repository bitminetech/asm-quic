import Proofs.QuicConnTellARM64Compare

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

open Quic.StreamFree.Registered (wordAt)

def rootLog (b : Buffers) : List Event :=
  [⟨b.entry+292,4,[(.read,b.connection+2184,8)]⟩]

theorem rootScope (e : Loaded l a) : Scoped os.profile a.b (rootLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 292)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2184,8)) (.inl (g.connRead (d := 2184) (by decide) (by decide))))) ?_
  exact .empty


theorem rootStep (e : Loaded l a) {u0 : Arm64.State} {v : Address} (act : Active a u0 292)
    (input : wordAt (bytes u0.mem) (a.b.connection+2184) = v) :
    ∃ t, Path engine os.profile a.b (rootLog a.b) u0 t ∧ Active a t 296 ∧
      reg t 20 = v ∧ bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.pc = a.b.entry+292 := act.pc
  have hit := g.connRead (d := 2184) (n := 8) (by decide) (by decide)
  have loc : reg u0 19 = a.b.connection := act.connection
  have val : u0.mem.read64 (reg u0 19+2184) = v := by
    have fit : (a.b.connection+2184).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst292 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [loc];exact .inl hit))
  let u1 := inst292 u0
  change Path engine os.profile a.b [⟨a.b.entry+292,4,[(.read,reg u0 19+2184,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+296 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  exact ⟨u1,r0,⟨act.frame,p1,act.sp,act.arena,act.actions,act.reserve,act.connection,act.live,act.vectors,act.platform⟩,val,rfl⟩

def againLog (b : Buffers) : List Event :=
  [⟨b.entry+376,4,[]⟩]

theorem againScope (e : Loaded l a) : Scoped os.profile a.b (againLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 376)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem againStep (e : Loaded l a) {v : Address} (act : Active a s 376)
    (ptr : reg s 20 = v) :
    ∃ t, Path engine os.profile a.b (againLog a.b) s t ∧ Active a t 296 ∧
      reg t 20 = v ∧ bytes t.mem = bytes s.mem := by
  have step := at_inst376 (s := s) e act.frame act.live act.pc
  have tgt : s.pc+(-80) = a.b.entry+296 := by
    rw [act.pc,BitVec.add_assoc];rfl
  rw [inst376,tgt] at step
  let t := {s with pc := a.b.entry+296}
  change Path engine os.profile a.b [⟨a.b.entry+376,4,[]⟩] s t at step
  exact ⟨t,step,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
    act.live,act.vectors,act.platform⟩,ptr,rfl⟩

def indexLog (b : Buffers) : List Event :=
  [⟨b.entry+296,4,[]⟩,
   ⟨b.entry+300,4,[]⟩]

theorem indexScope (e : Loaded l a) : Scoped os.profile a.b (indexLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 296)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 300)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem lastTest (v : Address) :
    ConditionHolds .EQ (AddWithCarry64 v 1 false).2 = decide (v = -1) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds,AddWithCarry64,← BitVec.toNat_inj]
  have := v.isLt
  omega

theorem indexStep (e : Loaded l a) {v : Address} (act : Active a s 296)
    (ptr : reg s 20 = v) :
    ∃ t, Path engine os.profile a.b (indexLog a.b) s t ∧ Active a t (if v = -1 then 380 else 304) ∧
      reg t 20 = v ∧ bytes t.mem = bytes s.mem := by
  have p0 : s.pc = a.b.entry+296 := act.pc
  have r0 := at_inst296 (s := s) e act.frame act.live p0
  let u1 := inst296 s
  change Path engine os.profile a.b [⟨a.b.entry+296,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+300 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : ConditionHolds .EQ u1.pstate = decide (v = -1) := by
    exact (lastTest (reg s 20)).trans (by rw [ptr])
  have r1 := at_inst300 (s := u1) e act.frame act.live p1
  simp only [inst300,test,decide_eq_true_eq] at r1
  by_cases take : v = -1
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+80 = a.b.entry+380 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+380}
    change Path engine os.profile a.b [⟨a.b.entry+300,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,act.live,act.vectors,act.platform⟩,ptr,rfl⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+4 = a.b.entry+304 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+304}
    change Path engine os.profile a.b [⟨a.b.entry+300,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,act.live,act.vectors,act.platform⟩,ptr,rfl⟩

end Quic.ConnTell.ARM64
