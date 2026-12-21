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

def wantLog (b : Buffers) : List Event :=
  [⟨b.entry+48,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+52,4,[]⟩,
   ⟨b.entry+56,4,[]⟩]

theorem wantScope (e : Loaded l a) : Scoped os.profile a.b (wantLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 48)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 52)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 56)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem wantStep (e : Loaded l a) {u0 : Arm64.State} {v : Address}
    (act : Active a u0 48)
    (input : wordAt (bytes u0.mem) (a.b.connection+72) = v) :
    ∃ t, Path engine os.profile a.b (wantLog a.b) u0 t ∧
      Active a t (if v &&& 2 = 0 then 268 else 60) ∧
      bytes t.mem = bytes u0.mem ∧ reg t 9 = v := by
  have g := e.geometry
  have p0 : u0.pc = a.b.entry+48 := act.pc
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have loc : reg u0 19 = a.b.connection := act.connection
  have val : u0.mem.read64 (reg u0 19+72) = v := by
    have fit : (a.b.connection+72).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst48 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [loc];exact .inl hit))
  let u1 := inst48 u0
  change Path engine os.profile a.b [⟨a.b.entry+48,4,[(.read,reg u0 19+72,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+52 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst52 (s := u1) e act.frame act.live p1
  let u2 := inst52 u1
  change Path engine os.profile a.b [⟨a.b.entry+52,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+56 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have test : ConditionHolds .EQ u2.pstate = decide (v &&& 2 = 0) := by
    change (((u0.mem.read64 (reg u0 19+72)) &&& 2) == 0) = _
    rw [val]
    apply Bool.eq_iff_iff.mpr
    simp
  have r2 := at_inst56 (s := u2) e act.frame act.live p2
  simp only [inst56,test,decide_eq_true_eq] at r2
  by_cases take : v &&& 2 = 0
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+212 = a.b.entry+268 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+268}
    change Path engine os.profile a.b [⟨a.b.entry+56,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl,val⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+4 = a.b.entry+60 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+60}
    change Path engine os.profile a.b [⟨a.b.entry+56,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl,val⟩

def knownLog (b : Buffers) : List Event :=
  [⟨b.entry+60,4,[]⟩,
   ⟨b.entry+64,4,[]⟩]

theorem knownScope (e : Loaded l a) : Scoped os.profile a.b (knownLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 60)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 64)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem knownStep (e : Loaded l a) {u0 : Arm64.State} {v : Address}
    (act : Active a u0 60)
    (prev : reg u0 9 = v) :
    ∃ t, Path engine os.profile a.b (knownLog a.b) u0 t ∧
      Active a t (if v &&& 1 ≠ 0 then 268 else 68) ∧
      bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.pc = a.b.entry+60 := act.pc
  have r0 := at_inst60 (s := u0) e act.frame act.live p0
  let u1 := inst60 u0
  change Path engine os.profile a.b [⟨a.b.entry+60,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+64 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : ConditionHolds .NE u1.pstate = decide (v &&& 1 ≠ 0) := by
    change (!(((reg u0 9) &&& 1) == 0)) = _
    rw [prev]
    apply Bool.eq_iff_iff.mpr
    simp
  have r1 := at_inst64 (s := u1) e act.frame act.live p1
  simp only [inst64,test,decide_eq_true_eq] at r1
  by_cases take : v &&& 1 ≠ 0
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+204 = a.b.entry+268 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+268}
    change Path engine os.profile a.b [⟨a.b.entry+64,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+4 = a.b.entry+68 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+68}
    change Path engine os.profile a.b [⟨a.b.entry+64,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl⟩

def phaseLog (b : Buffers) : List Event :=
  [⟨b.entry+68,4,[(.read,b.connection+8,8)]⟩,
   ⟨b.entry+72,4,[]⟩,
   ⟨b.entry+76,4,[]⟩]

theorem phaseScope (e : Loaded l a) : Scoped os.profile a.b (phaseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 68)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+8,8)) (show reads os.profile a.b (a.b.connection+8) 8 from .inl (g.connRead (d := 8) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 76)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem phaseStep (e : Loaded l a) {u0 : Arm64.State} {v : Address}
    (act : Active a u0 68)
    (input : wordAt (bytes u0.mem) (a.b.connection+8) = v) :
    ∃ t, Path engine os.profile a.b (phaseLog a.b) u0 t ∧
      Active a t (if v ≠ 2 then 268 else 80) ∧
      bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.pc = a.b.entry+68 := act.pc
  have hit := g.connRead (d := 8) (n := 8) (by decide) (by decide)
  have loc : reg u0 19 = a.b.connection := act.connection
  have val : u0.mem.read64 (reg u0 19+8) = v := by
    have fit : (a.b.connection+8).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst68 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [loc];exact .inl hit))
  let u1 := inst68 u0
  change Path engine os.profile a.b [⟨a.b.entry+68,4,[(.read,reg u0 19+8,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+72 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst72 (s := u1) e act.frame act.live p1
  let u2 := inst72 u1
  change Path engine os.profile a.b [⟨a.b.entry+72,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+76 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have test : ConditionHolds .NE u2.pstate = decide (v ≠ 2) := by
    exact (cmpNE (u0.mem.read64 (reg u0 19+8)) 2).trans (by rw [val])
  have r2 := at_inst76 (s := u2) e act.frame act.live p2
  simp only [inst76,test,decide_eq_true_eq] at r2
  by_cases take : v ≠ 2
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+192 = a.b.entry+268 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+268}
    change Path engine os.profile a.b [⟨a.b.entry+76,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+4 = a.b.entry+80 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+80}
    change Path engine os.profile a.b [⟨a.b.entry+76,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl⟩

end Quic.ConnTell.ARM64
