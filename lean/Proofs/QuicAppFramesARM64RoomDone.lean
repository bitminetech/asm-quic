import Proofs.QuicAppFramesARM64ControlTests
namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Arm64
variable {s : Arm64.State} {n : Nat}

theorem cmpEq (x y : Address) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
  have := x.isLt
  have := y.isLt
  omega

def roomDoneLog (b : Buffers) : List Event :=
  [⟨b.entry+92,4,[]⟩,⟨b.entry+96,4,[]⟩]

theorem roomDoneScope (e : Loaded l a) : Scoped os.profile a.b (roomDoneLog a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 92)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.cons (e.geometry.observed (d := 96)
    (by rw [size os];decide) (by decide) noAccess) .empty

theorem roomDone (e : Loaded l a) (h : Active a s 92 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomDoneLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 1 then 188 else 100) n := by
  have p0 : s.pc = a.b.entry + 92 := h.pc
  let u1 := inst92 s
  have r0 := at_inst92 e h.frame h.live p0
  have p1 : u1.pc = a.b.entry + 96 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst96 (s := u1) e h.frame h.live p1
  have path : Path engine os.profile a.b (roomDoneLog a.b) s (inst96 u1) := by
    simpa [roomDoneLog,observe,p0,p1] using r0.append r1
  have branch : ConditionHolds .EQ u1.pstate = decide (a.b.q.room - n < 1) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 21) (~~~(reg s 22)) true).2 = _
    rw [cmpEq,h.cursor,h.limit]
    simp only [noRoom fit]
  rw [inst96,branch] at path
  by_cases chosen : a.b.q.room - n < 1
  · have target : u1.pc+92 = a.b.entry+188 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u1.pc+4 = a.b.entry+100 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.AppFrames.ARM64
