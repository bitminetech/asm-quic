import Proofs.QuicAppFramesARM64LookupSites

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 1300000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Arm64
variable {s : Arm64.State} {n : Nat}

def testIndexLog (b : Buffers) : List Event :=
  [⟨b.entry+768,4,[]⟩,
   ⟨b.entry+772,4,[]⟩]

theorem testIndexScope (e : Loaded l a) : Scoped os.profile a.b (testIndexLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 768)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 772)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem testIndex (e : Loaded l a) (h : Active a s 768 n) {index : Address}
    (value : reg s 24 = index) :
    ∃ t, Path engine os.profile a.b (testIndexLog a.b) s t ∧ t.mem = s.mem ∧ reg t 24 = index ∧
      Active a t (if index = 0xffffffffffffffff then 892 else 776) n := by
  have p1 : s.pc = a.b.entry+768 := h.pc
  let u2 := inst768 s
  have r1 := at_inst768 (s := s) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+768,4,[]⟩] s u2 at r1
  have p2 : u2.pc = a.b.entry + 772 := by
    change s.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst772 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+772,4,[]⟩] u2 (inst772 u2) at r2
  have path : Path engine os.profile a.b (testIndexLog a.b) s (inst772 u2) :=
    r1.append r2
  have branch : ConditionHolds .EQ u2.pstate = decide (index = 0xffffffffffffffff) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 24) 1 false).2 = _
    rw [value,pendingTest];rfl
  rw [inst772,branch] at path
  by_cases chosen : index = 0xffffffffffffffff
  · have target : u2.pc+120 = a.b.entry+892 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,value,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+776 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,value,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.AppFrames.ARM64
