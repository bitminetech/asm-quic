import Proofs.QuicOnAckARM64Notice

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

def flightLog (b : Buffers) : List Event :=
  [⟨b.entry+484,4,[]⟩,
   ⟨b.entry+488,4,[]⟩]

theorem flightScope (e : Loaded l a) : Scoped os.profile a.b (flightLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 484)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 488)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem flight (e : Loaded l a) (h : Candidate a q k m u z v n row s 484) :
    ∃ t, Path engine os.profile a.b (flightLog a.b) s t ∧
      Candidate a q k m u z v n row t (if row.info &&& 67108864 = 0 then 500 else 492) := by
  have act := h.cursor.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+484 := act.pc
  have r0 := at_inst484 (s := u0) e act.frame act.live p0
  let u1 := inst484 u0
  change Path engine os.profile a.b [⟨a.b.entry+484,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+488 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : ConditionHolds .EQ u1.pstate = decide (row.info &&& 67108864 = 0) := by
    change ((reg s 9 &&& 67108864) == 0) = _
    rw [h.info];exact Bool.eq_iff_iff.mpr (by simp)
  have r1 := at_inst488 (s := u1) e act.frame act.live p1
  simp only [inst488,test,decide_eq_true_eq] at r1
  by_cases take : row.info &&& 67108864 = 0
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+(12) = a.b.entry+500 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+500}
    change Path engine os.profile a.b [⟨a.b.entry+488,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.cursor.sweep.bank,h.cursor.sweep.batch,h.cursor.sweep.selected⟩,h.cursor.index⟩,h.ptr,h.info⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+(4) = a.b.entry+492 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+492}
    change Path engine os.profile a.b [⟨a.b.entry+488,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.cursor.sweep.bank,h.cursor.sweep.batch,h.cursor.sweep.selected⟩,h.cursor.index⟩,h.ptr,h.info⟩

end Quic.OnAck.ARM64
