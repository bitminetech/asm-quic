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

def eligibleLog (b : Buffers) : List Event :=
  [⟨b.entry+268,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+272,4,[]⟩,
   ⟨b.entry+276,4,[]⟩]

theorem eligibleScope (e : Loaded l a) : Scoped os.profile a.b (eligibleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 268)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (g.connRead (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 272)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 276)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem eligibleStep (e : Loaded l a) {u0 : Arm64.State} {v : Address}
    (act : Active a u0 268)
    (input : wordAt (bytes u0.mem) (a.b.connection+72) = v) :
    ∃ t, Path engine os.profile a.b (eligibleLog a.b) u0 t ∧
      Active a t (if v &&& 1 = 0 then 380 else 280) ∧
      bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.pc = a.b.entry+268 := act.pc
  have hit := g.connRead (d := 72) (n := 8) (by decide) (by decide)
  have loc : reg u0 19 = a.b.connection := act.connection
  have val : u0.mem.read64 (reg u0 19+72) = v := by
    have fit : (a.b.connection+72).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst268 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [loc];exact .inl hit))
  let u1 := inst268 u0
  change Path engine os.profile a.b [⟨a.b.entry+268,4,[(.read,reg u0 19+72,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+272 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst272 (s := u1) e act.frame act.live p1
  let u2 := inst272 u1
  change Path engine os.profile a.b [⟨a.b.entry+272,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+276 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have test : ConditionHolds .EQ u2.pstate = decide (v &&& 1 = 0) := by
    change (((u0.mem.read64 (reg u0 19+72)) &&& 1) == 0) = _
    rw [val]
    apply Bool.eq_iff_iff.mpr
    simp
  have r2 := at_inst276 (s := u2) e act.frame act.live p2
  simp only [inst276,test,decide_eq_true_eq] at r2
  by_cases take : v &&& 1 = 0
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+104 = a.b.entry+380 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+380}
    change Path engine os.profile a.b [⟨a.b.entry+276,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+4 = a.b.entry+280 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+280}
    change Path engine os.profile a.b [⟨a.b.entry+276,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl⟩

def activeLog (b : Buffers) : List Event :=
  [⟨b.entry+280,4,[(.read,b.connection+8,8)]⟩,
   ⟨b.entry+284,4,[]⟩,
   ⟨b.entry+288,4,[]⟩]

theorem activeScope (e : Loaded l a) : Scoped os.profile a.b (activeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 280)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+8,8)) (show reads os.profile a.b (a.b.connection+8) 8 from .inl (g.connRead (d := 8) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 284)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 288)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem activeStep (e : Loaded l a) {u0 : Arm64.State} {v : Address}
    (act : Active a u0 280)
    (input : wordAt (bytes u0.mem) (a.b.connection+8) = v) :
    ∃ t, Path engine os.profile a.b (activeLog a.b) u0 t ∧
      Active a t (if v ≠ 2 then 380 else 292) ∧
      bytes t.mem = bytes u0.mem := by
  have g := e.geometry
  have p0 : u0.pc = a.b.entry+280 := act.pc
  have hit := g.connRead (d := 8) (n := 8) (by decide) (by decide)
  have loc : reg u0 19 = a.b.connection := act.connection
  have val : u0.mem.read64 (reg u0 19+8) = v := by
    have fit : (a.b.connection+8).toNat + 8 ≤ 2^64 := subvalid g.state hit
    rw [loc,read_word _ _ fit]
    exact input
  have r0 := at_inst280 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [loc];exact .inl hit))
  let u1 := inst280 u0
  change Path engine os.profile a.b [⟨a.b.entry+280,4,[(.read,reg u0 19+8,8)]⟩] u0 u1 at r0
  rw [loc] at r0
  have p1 : u1.pc = a.b.entry+284 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst284 (s := u1) e act.frame act.live p1
  let u2 := inst284 u1
  change Path engine os.profile a.b [⟨a.b.entry+284,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+288 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have test : ConditionHolds .NE u2.pstate = decide (v ≠ 2) := by
    exact (cmpNE (u0.mem.read64 (reg u0 19+8)) 2).trans (by rw [val])
  have r2 := at_inst288 (s := u2) e act.frame act.live p2
  simp only [inst288,test,decide_eq_true_eq] at r2
  by_cases take : v ≠ 2
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+92 = a.b.entry+380 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+380}
    change Path engine os.profile a.b [⟨a.b.entry+288,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+4 = a.b.entry+292 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+292}
    change Path engine os.profile a.b [⟨a.b.entry+288,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),
      ⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl⟩

end Quic.ConnTell.ARM64
