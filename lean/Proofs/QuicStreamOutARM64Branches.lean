import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64Advance

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {v : Address} {i : Nat}
open Arm64
def chooseLostLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1152,4,[]⟩]

theorem chooseLostScope (e : Loaded l a) : Scoped os.profile a.b (chooseLostLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1152)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem chooseLost (e : Loaded l a) (h : Active a s 1152 i)
    (code : reg s 24 = sel.word) (count : reg s 0 = v) :
    ∃ t, Path engine os.profile a.b (chooseLostLog os.profile a.b) s t ∧
      Active a t (if sel = .lost then 864 else 1156) i ∧
      bytes t.mem = bytes s.mem ∧ reg t 24 = sel.word ∧ reg t 0 = v := by
  have p0 : s.pc = a.b.entry+1152 := h.pc
  have r0 := at_inst1152 e h.frame h.live p0
  have path : Path engine os.profile a.b (chooseLostLog os.profile a.b) s (inst1152 s) := r0
  have branch : sel.word = 0 ↔ sel = .lost := by cases sel <;> decide
  simp only [inst1152,code,branch] at path
  by_cases yes : sel = .lost
  · have target : s.pc+(-288) = a.b.entry+864 := by rw [p0,BitVec.add_assoc];rfl
    rw [if_pos yes,target] at path
    rw [if_pos yes]
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,rfl,code,count⟩
  · have target : s.pc+4 = a.b.entry+1156 := by rw [p0,BitVec.add_assoc];rfl
    rw [if_neg yes,target] at path
    rw [if_neg yes]
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,rfl,code,count⟩

def chooseFinishLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1156,4,[]⟩,
   ⟨b.entry+1160,4,[]⟩]

theorem chooseFinishScope (e : Loaded l a) : Scoped os.profile a.b (chooseFinishLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1156)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1160)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem chooseFinish (e : Loaded l a) (h : Active a s 1156 i)
    (code : reg s 24 = sel.word) (count : reg s 0 = v) :
    ∃ t, Path engine os.profile a.b (chooseFinishLog os.profile a.b) s t ∧
      Active a t (if sel = .finish then 956 else 1164) i ∧
      bytes t.mem = bytes s.mem ∧ reg t 24 = sel.word ∧ reg t 0 = v := by
  have p0 : s.pc = a.b.entry+1156 := h.pc
  have r0 := at_inst1156 e h.frame h.live p0
  let u := inst1156 s
  have p1 : u.pc = a.b.entry+1160 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1160 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (chooseFinishLog os.profile a.b) s (inst1160 u) :=
    r0.append r1
  have branch : ConditionHolds .EQ u.pstate = decide (sel = .finish) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 24) (~~~(1#64)) true).2 = _
    rw [code];cases sel <;> decide
  rw [inst1160,branch] at path
  simp only [decide_eq_true_eq] at path
  by_cases yes : sel = .finish
  · have target : u.pc+(-204) = a.b.entry+956 := by rw [p1,BitVec.add_assoc];rfl
    rw [if_pos yes,target] at path
    rw [if_pos yes]
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,rfl,code,count⟩
  · have target : u.pc+4 = a.b.entry+1164 := by rw [p1,BitVec.add_assoc];rfl
    rw [if_neg yes,target] at path
    rw [if_neg yes]
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,rfl,code,count⟩

end Quic.StreamOut.ARM64
