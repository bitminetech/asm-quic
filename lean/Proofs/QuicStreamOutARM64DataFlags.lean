import Proofs.QuicStreamOutARM64DataSites

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Arm64
variable {s : Arm64.State} {n : Nat}

def resetFlagLog (b : Buffers) : List Event :=
  [⟨b.entry+816,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+820,4,[]⟩,
   ⟨b.entry+824,4,[]⟩]

theorem resetFlagScope (e : Loaded l a) : Scoped os.profile a.b (resetFlagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 816)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 820)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 824)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem resetFlag (e : Loaded l a) (h : Active a s 816 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (resetFlagLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 2048 ≠ 0 then 1216 else 828) n := by
  have p0 : s.pc = a.b.entry + 816 := h.pc
  have value : s.mem.read64 (reg s 20+48) = flags := by
    rw [h.stream]; exact data
  let u1 := inst816 s
  have r0 := at_inst816 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.stream];exact .inl e.geometry.flagRange.1))
  change Path engine os.profile a.b [⟨a.b.entry+816,4,[(.read,reg s 20+48,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have p1 : u1.pc = a.b.entry + 820 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst820 u1
  have r1 := at_inst820 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+820,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 824 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst824 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+824,4,[]⟩] u2 (inst824 u2) at r2
  have path : Path engine os.profile a.b (resetFlagLog a.b) s (inst824 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .NE u2.pstate = decide (flags &&& 2048 ≠ 0) := by
    change (!((s.mem.read64 (reg s 20+48) &&& 2048) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst824,branch] at path
  by_cases chosen : flags &&& 2048 ≠ 0
  · have target : u2.pc+392 = a.b.entry+1216 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+828 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

def retryFlagLog (b : Buffers) : List Event :=
  [⟨b.entry+912,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+916,4,[]⟩,
   ⟨b.entry+920,4,[]⟩]

theorem retryFlagScope (e : Loaded l a) : Scoped os.profile a.b (retryFlagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 912)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 916)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 920)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retryFlag (e : Loaded l a) (h : Active a s 912 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (retryFlagLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 128 = 0 then 968 else 924) n := by
  have p0 : s.pc = a.b.entry + 912 := h.pc
  have value : s.mem.read64 (reg s 20+48) = flags := by
    rw [h.stream]; exact data
  let u1 := inst912 s
  have r0 := at_inst912 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.stream];exact .inl e.geometry.flagRange.1))
  change Path engine os.profile a.b [⟨a.b.entry+912,4,[(.read,reg s 20+48,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have p1 : u1.pc = a.b.entry + 916 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst916 u1
  have r1 := at_inst916 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+916,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 920 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst920 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+920,4,[]⟩] u2 (inst920 u2) at r2
  have path : Path engine os.profile a.b (retryFlagLog a.b) s (inst920 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .EQ u2.pstate = decide (flags &&& 128 = 0) := by
    change (((s.mem.read64 (reg s 20+48) &&& 128) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst920,branch] at path
  by_cases chosen : flags &&& 128 = 0
  · have target : u2.pc+48 = a.b.entry+968 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+924 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.StreamOut.ARM64
