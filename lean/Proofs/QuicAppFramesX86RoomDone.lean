import Proofs.QuicAppFramesX86ControlTests
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu} {n : Nat}

theorem cmpEq (a b : Address) (f : Flags) :
    Cc.e.eval (Flags.sub .q a b f) = decide (a = b) := by
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega


def roomDoneLog (b : Buffers) : List Event :=
  [⟨b.entry+78,3,[]⟩,⟨b.entry+81,2,[]⟩]

theorem roomDoneScope (e : Loaded l a) : Scoped os.profile a.b (roomDoneLog a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 78)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact Scoped.cons (e.geometry.observed (d := 81)
    (by rw [size os];decide) (by decide) noAccess) .empty

theorem roomDone (e : Loaded l a) (h : Active a s 78 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (roomDoneLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.q.room - n < 1 then 182 else 83) n := by
  have p0 : s.rip = a.b.entry + 78 := h.pc
  let u1 := inst78 s
  have r0 := at_inst78 e h.frame h.live p0
  have p1 : u1.rip = a.b.entry + 81 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst81 (s := u1) e h.frame h.live p1
  have path : Path engine os.profile a.b (roomDoneLog a.b) s (inst81 u1) := by
    simpa [roomDoneLog,observe,p0,p1] using r0.append r1
  have branch : Cc.e.eval u1.flags = decide (a.b.q.room - n < 1) := by
    change Cc.e.eval (Flags.sub .q s.regs.r12 s.regs.r13 s.flags) = _
    rw [cmpEq,h.cursor,h.limit]
    simp only [noRoom fit]
  rw [inst81,branch] at path
  by_cases chosen : a.b.q.room - n < 1
  · have target : u1.rip+2+99 = a.b.entry+182 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+182) = true :=
      (e.executable _ (e.geometry.site (d := 182) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+2 = a.b.entry+83 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.AppFrames.X86_64
