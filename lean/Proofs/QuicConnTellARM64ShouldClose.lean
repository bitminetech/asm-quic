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

def pendingGoneLog (b : Buffers) : List Event :=
  [⟨b.entry+380,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+384,4,[]⟩,
   ⟨b.entry+388,4,[]⟩]

theorem pendingGoneScope (e : Loaded l a) : Scoped os.profile a.b (pendingGoneLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 380)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 384)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 388)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem pendingGoneStep (e : Loaded l a) {u0 : Arm64.State} {v : Address}
    (act : Active a u0 380)
    (input : wordAt (bytes u0.mem) (a.b.connection+72) = v) :
    ∃ t, Path engine os.profile a.b (pendingGoneLog a.b) u0 t ∧
      Active a t (if v &&& 4 = 0 then 636 else 392) ∧
      bytes t.mem = bytes u0.mem ∧ reg t 9 = v := by
  have g := e.geometry
  have p0 : u0.pc = a.b.entry+380 := act.pc
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have loc : reg u0 19 = a.b.connection := act.connection
  have val : u0.mem.read64 (reg u0 19+72) = v := by
    have fit : (a.b.connection+72).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst380 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [loc];exact .inl hit))
  let u1 := inst380 u0
  change Path engine os.profile a.b [⟨a.b.entry+380,4,[(.read,reg u0 19+72,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+384 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst384 (s := u1) e act.frame act.live p1
  let u2 := inst384 u1
  change Path engine os.profile a.b [⟨a.b.entry+384,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+388 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have test : ConditionHolds .EQ u2.pstate = decide (v &&& 4 = 0) := by
    change (((u0.mem.read64 (reg u0 19+72)) &&& 4) == 0) = _
    rw [val]
    apply Bool.eq_iff_iff.mpr
    simp
  have r2 := at_inst388 (s := u2) e act.frame act.live p2
  simp only [inst388,test,decide_eq_true_eq] at r2
  by_cases take : v &&& 4 = 0
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+248 = a.b.entry+636 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+636}
    change Path engine os.profile a.b [⟨a.b.entry+388,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl,val⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+4 = a.b.entry+392 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+392}
    change Path engine os.profile a.b [⟨a.b.entry+388,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl,val⟩

def earlyLog (b : Buffers) : List Event :=
  [⟨b.entry+392,4,[(.read,b.connection+8,8)]⟩,
   ⟨b.entry+396,4,[]⟩,
   ⟨b.entry+400,4,[]⟩]

theorem earlyScope (e : Loaded l a) : Scoped os.profile a.b (earlyLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 392)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+8,8)) (show reads os.profile a.b (a.b.connection+8) 8 from .inl (g.connRead (d := 8) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 396)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 400)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem earlyStep (e : Loaded l a) {u0 : Arm64.State} {v fl : Address}
    (act : Active a u0 392)
    (input : wordAt (bytes u0.mem) (a.b.connection+8) = v)
    (prev : reg u0 9 = fl) :
    ∃ t, Path engine os.profile a.b (earlyLog a.b) u0 t ∧
      Active a t (if v.toNat < 3 then 636 else 404) ∧
      bytes t.mem = bytes u0.mem ∧ reg t 9 = fl := by
  have g := e.geometry
  have p0 : u0.pc = a.b.entry+392 := act.pc
  have hit := g.connRead (d := 8) (n := 8) (by decide) (by decide)
  have loc : reg u0 19 = a.b.connection := act.connection
  have val : u0.mem.read64 (reg u0 19+8) = v := by
    have fit : (a.b.connection+8).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst392 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [loc];exact .inl hit))
  let u1 := inst392 u0
  change Path engine os.profile a.b [⟨a.b.entry+392,4,[(.read,reg u0 19+8,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+396 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst396 (s := u1) e act.frame act.live p1
  let u2 := inst396 u1
  change Path engine os.profile a.b [⟨a.b.entry+396,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+400 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have test : ConditionHolds .CC u2.pstate = decide (v.toNat < 3) := by
    exact (unsignedBelow (u0.mem.read64 (reg u0 19+8)) 3).trans (by rw [val];rfl)
  have r2 := at_inst400 (s := u2) e act.frame act.live p2
  simp only [inst400,test,decide_eq_true_eq] at r2
  by_cases take : v.toNat < 3
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+236 = a.b.entry+636 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+636}
    change Path engine os.profile a.b [⟨a.b.entry+400,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl,prev⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+4 = a.b.entry+404 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+404}
    change Path engine os.profile a.b [⟨a.b.entry+400,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl,prev⟩

def visibleLog (b : Buffers) : List Event :=
  [⟨b.entry+404,4,[]⟩,
   ⟨b.entry+408,4,[]⟩]

theorem visibleScope (e : Loaded l a) : Scoped os.profile a.b (visibleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 404)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 408)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem visibleStep (e : Loaded l a) {u0 : Arm64.State} {v : Address}
    (act : Active a u0 404)
    (prev : reg u0 9 = v) :
    ∃ t, Path engine os.profile a.b (visibleLog a.b) u0 t ∧
      Active a t (if v &&& 1 ≠ 0 then 508 else 412) ∧
      bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.pc = a.b.entry+404 := act.pc
  have r0 := at_inst404 (s := u0) e act.frame act.live p0
  let u1 := inst404 u0
  change Path engine os.profile a.b [⟨a.b.entry+404,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+408 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : ConditionHolds .NE u1.pstate = decide (v &&& 1 ≠ 0) := by
    change (!(((reg u0 9) &&& 1) == 0)) = _
    rw [prev]
    apply Bool.eq_iff_iff.mpr
    simp
  have r1 := at_inst408 (s := u1) e act.frame act.live p1
  simp only [inst408,test,decide_eq_true_eq] at r1
  by_cases take : v &&& 1 ≠ 0
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+100 = a.b.entry+508 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+508}
    change Path engine os.profile a.b [⟨a.b.entry+408,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+4 = a.b.entry+412 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+412}
    change Path engine os.profile a.b [⟨a.b.entry+408,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl⟩

def inboundLog (b : Buffers) : List Event :=
  [⟨b.entry+412,4,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+416,4,[]⟩]

theorem inboundScope (e : Loaded l a) : Scoped os.profile a.b (inboundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 412)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8)) (show reads os.profile a.b (a.b.connection+16) 8 from .inl (g.connRead (d := 16) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 416)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem inboundStep (e : Loaded l a) {u0 : Arm64.State} {v : Address}
    (act : Active a u0 412)
    (input : wordAt (bytes u0.mem) (a.b.connection+16) = v) :
    ∃ t, Path engine os.profile a.b (inboundLog a.b) u0 t ∧
      Active a t (if v ≠ 0 then 624 else 420) ∧
      bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.pc = a.b.entry+412 := act.pc
  have hit := g.connRead (d := 16) (n := 8) (by decide) (by decide)
  have loc : reg u0 19 = a.b.connection := act.connection
  have val : u0.mem.read64 (reg u0 19+16) = v := by
    have fit : (a.b.connection+16).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst412 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [loc];exact .inl hit))
  let u1 := inst412 u0
  change Path engine os.profile a.b [⟨a.b.entry+412,4,[(.read,reg u0 19+16,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+416 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : decide (reg u1 10 ≠ 0) = decide (v ≠ 0) := by
    change decide (u0.mem.read64 (reg u0 19+16) ≠ 0) = _
    rw [val]
  have r1 := at_inst416 (s := u1) e act.frame act.live p1
  have step : inst416 u1 = (if v ≠ 0 then {u1 with pc := u1.pc+208} else {u1 with pc := u1.pc+4}) := by
    unfold inst416
    have hv : reg u1 10 = v := val
    rw [hv];by_cases hv : v = 0 <;> simp [hv]
  rw [step] at r1
  by_cases take : v ≠ 0
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+208 = a.b.entry+624 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+624}
    change Path engine os.profile a.b [⟨a.b.entry+416,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+4 = a.b.entry+420 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+420}
    change Path engine os.profile a.b [⟨a.b.entry+416,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append (r1),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl⟩

end Quic.ConnTell.ARM64
