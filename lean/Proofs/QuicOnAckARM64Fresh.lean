import Proofs.QuicOnAckARM64Seek

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

structure Covered (a : Invocation os) (q : Request) (k : SpaceID)
    (m u : Bytes) (z : Evidence) (v n : Address) (row : Receipt) (s : Arm64.State) (i : Nat) : Prop where
  walk : Walking a q k m u z v n s i
  number : reg s 12 = row.number
  info : reg s 11 = row.info

def freshLog (b : Buffers) : List Event :=
  [⟨b.entry+260,4,[]⟩,
   ⟨b.entry+264,4,[]⟩,
   ⟨b.entry+268,4,[]⟩]

theorem freshScope (e : Loaded l a) : Scoped os.profile a.b (freshLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 260)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 264)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 268)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem fresh (e : Loaded l a) (h : Covered a q k m u z v n row s 260)
    :
    ∃ t, Path engine os.profile a.b (freshLog a.b) s t ∧
      Covered a q k m u z v n row t (if row.info &&& 12 ≠ 8 then 300 else 272) := by
  have act := h.walk.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+260 := act.pc
  have r0 := at_inst260 (s := u0) e act.frame act.live p0
  let u1 := inst260 u0
  change Path engine os.profile a.b [⟨a.b.entry+260,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+264 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst264 (s := u1) e act.frame act.live p1
  let u2 := inst264 u1
  change Path engine os.profile a.b [⟨a.b.entry+264,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+268 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have check : ConditionHolds .NE u2.pstate = decide (row.info &&& 12 ≠ 8) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 11 &&& 12) (~~~(8#64)) true).2 = _
    rw [cmpNE,h.info];rfl
  have r2 := at_inst268 (s := u2) e act.frame act.live p2
  simp only [inst268,check,decide_eq_true_eq] at r2
  by_cases take : row.info &&& 12 ≠ 8
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+(32) = a.b.entry+300 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+300}
    change Path engine os.profile a.b [⟨a.b.entry+268,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.walk.sweep.bank,h.walk.sweep.batch,h.walk.sweep.selected⟩,
      h.walk.ptr,h.walk.left⟩,h.number,h.info⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+(4) = a.b.entry+272 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+272}
    change Path engine os.profile a.b [⟨a.b.entry+268,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.walk.sweep.bank,h.walk.sweep.batch,h.walk.sweep.selected⟩,
      h.walk.ptr,h.walk.left⟩,h.number,h.info⟩

end Quic.OnAck.ARM64
