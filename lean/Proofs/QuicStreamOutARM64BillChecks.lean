import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64Counters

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

open Arm64
variable {n : Nat}

def shortWriteLog (b : Buffers) : List Event :=
  [⟨b.entry+1192,4,[]⟩,
   ⟨b.entry+1196,4,[]⟩]

theorem shortWriteScope (e : Loaded l a) : Scoped os.profile a.b (shortWriteLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1192)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1196)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem shortWrite (e : Loaded l a) (src : Billing a s 1192 q job n)
    (actual : n < 2^64) (request : job.count < 2^64) :
    ∃ t, Path engine os.profile a.b (shortWriteLog a.b) s t ∧
      Billing a t (if n < job.count then 1216 else 1200) q job n := by
  have h := src.active
  have p0 : s.pc = a.b.entry+1192 := h.pc
  let u := inst1192 s
  have r0 := at_inst1192 (s := s) e h.frame h.live p0
  have p1 : u.pc = a.b.entry+1196 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1196 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (shortWriteLog a.b) s (inst1196 u) := r0.append r1
  have branch : ConditionHolds .CC u.pstate = decide (n < job.count) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 0) (~~~(reg s 2)) true).2 = _
    rw [unsignedBelow,src.actual,src.count,wordNat actual,wordNat request]
  rw [inst1196,branch] at path
  by_cases yes : n < job.count
  · have target : u.pc+20 = a.b.entry+1216 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos yes,target] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,src.snapshot,src.actual,src.flag,src.count⟩
  · have target : u.pc+4 = a.b.entry+1200 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg yes,target] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,src.snapshot,src.actual,src.flag,src.count⟩

def withoutFinLog (b : Buffers) : List Event :=
  [⟨b.entry+1200,4,[]⟩]

theorem withoutFinScope (e : Loaded l a) : Scoped os.profile a.b (withoutFinLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1200)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem withoutFin (e : Loaded l a) (src : Billing a s 1200 q job n) :
    ∃ t, Path engine os.profile a.b (withoutFinLog a.b) s t ∧
      Billing a t (if job.fin = false then 1216 else 1204) q job n := by
  have h := src.active
  have p0 : s.pc = a.b.entry+1200 := h.pc
  have path := at_inst1200 e h.frame h.live p0
  have branch : reg s 1 = 0 ↔ job.fin = false := by rw [src.flag];cases job.fin <;> decide
  simp only [inst1200,branch] at path
  by_cases yes : job.fin = false
  · have target : s.pc+16 = a.b.entry+1216 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    simp only [if_pos yes,target] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,src.snapshot,src.actual,src.flag,src.count⟩
  · have target : s.pc+4 = a.b.entry+1204 := by rw [p0,BitVec.add_assoc];rfl
    simp only [if_neg yes,target] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩,src.snapshot,src.actual,src.flag,src.count⟩

end Quic.StreamOut.ARM64
