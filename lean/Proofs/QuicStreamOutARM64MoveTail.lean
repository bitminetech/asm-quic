import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64Move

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

def moveTailLog (b : Buffers) : List Event :=
  [⟨b.entry+880,4,[]⟩,
   ⟨b.entry+884,4,[]⟩]

theorem moveTailScope (e : Loaded l a) : Scoped os.profile a.b (moveTailLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 880)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 884)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem moveTail (e : Loaded l a) (src : DataAt a s 880 (moveHead q n))
    (value : (reg s 10).toNat = ((q.losses.slot 0).first+n))
    (last : (reg s 11).toNat = (q.losses.slot 0).stop) :
    ∃ t, Path engine os.profile a.b (moveTailLog a.b) s t ∧
      DataAt a t (if n < (lossJob q).count then 828 else 888) (moveHead q n) := by
  have h := src.1
  have p0 : s.pc = a.b.entry+880 := h.pc
  let u := inst880 s
  have r0 := at_inst880 (s := s) e h.frame h.live p0
  have p1 : u.pc = a.b.entry+884 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst884 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (moveTailLog a.b) s (inst884 u) := r0.append r1
  have test : ConditionHolds .CC u.pstate = decide (n < (lossJob q).count) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 10) (~~~(reg s 11)) true).2 = _
    rw [unsignedBelow,value,last]
    exact decide_eq_decide.mpr (moveShort q n)
  rw [inst884,test] at path
  by_cases short : n < (lossJob q).count
  · have target : u.pc+(-56) = a.b.entry+828 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos short,target] at path ⊢
    exact ⟨_,path,src.step ⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩ rfl⟩
  · have target : u.pc+4 = a.b.entry+888 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg short,target] at path ⊢
    exact ⟨_,path,src.step ⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩ rfl⟩

end Quic.StreamOut.ARM64
