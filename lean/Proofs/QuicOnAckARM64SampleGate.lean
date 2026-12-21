import Proofs.QuicOnAckARM64Unwind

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

def sampleGateLog (b : Buffers) : List Event :=
  [⟨b.entry+540,4,[]⟩,
   ⟨b.entry+544,4,[]⟩,
   ⟨b.entry+548,4,[]⟩]

theorem sampleGateScope (e : Loaded l a) : Scoped os.profile a.b (sampleGateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 540)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 544)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 548)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem sampleGate (e : Loaded l a) (h : Sweep a q k m u z s 540) :
    ∃ t, Path engine os.profile a.b (sampleGateLog a.b) s t ∧
      Sweep a q k m u z t (if z.flags &&& 6 ≠ 6 then 616 else 552) := by
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+540 := act.pc
  have r0 := at_inst540 (s := u0) e act.frame act.live p0
  let u1 := inst540 u0
  change Path engine os.profile a.b [⟨a.b.entry+540,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+544 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst544 (s := u1) e act.frame act.live p1
  let u2 := inst544 u1
  change Path engine os.profile a.b [⟨a.b.entry+544,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+548 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have check : ConditionHolds .NE u2.pstate = decide (z.flags &&& 6 ≠ 6) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 25 &&& 6) (~~~(6#64)) true).2 = _
    rw [cmpNE,h.batch];rfl
  have r2 := at_inst548 (s := u2) e act.frame act.live p2
  simp only [inst548,check,decide_eq_true_eq] at r2
  by_cases take : z.flags &&& 6 ≠ 6
  · rw [if_pos take] at r2 ⊢
    have tgt : u2.pc+(68) = a.b.entry+616 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+616}
    change Path engine os.profile a.b [⟨a.b.entry+548,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.pc+(4) = a.b.entry+552 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+552}
    change Path engine os.profile a.b [⟨a.b.entry+548,4,[]⟩] u2 t at r2
    exact ⟨t,r0.append (r1.append (r2)),⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩

end Quic.OnAck.ARM64
