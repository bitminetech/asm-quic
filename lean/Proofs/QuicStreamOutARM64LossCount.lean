import Proofs.QuicStreamOutHeadLoss
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64LostSites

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

def lossCountLog (b : Buffers) : List Event :=
  [⟨b.entry+828,4,[(.read,b.stream+128,8)]⟩,
   ⟨b.entry+832,4,[]⟩,
   ⟨b.entry+836,4,[]⟩]

theorem lossCountScope (e : Loaded l a) : Scoped os.profile a.b (lossCountLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 828)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+128,8)) (show reads os.profile a.b (a.b.stream+128) 8 from
        .inl (g.streamRead (i := 128) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 832)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 836)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem lossCount (e : Loaded l a) (h : Active a s 828 n) {flags : Address}
    (data : s.mem.read64 (a.b.stream+128) = flags) :
    ∃ t, Path engine os.profile a.b (lossCountLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 255 = 0 then 912 else 840) n := by
  have p0 : s.pc = a.b.entry + 828 := h.pc
  have value : s.mem.read64 (reg s 20+128) = flags := by
    rw [h.stream]; exact data
  let u1 := inst828 s
  have r0 := at_inst828 (s := s) e h.frame h.live p0
    (h.frame.read e _ _ (by rw [h.stream];exact .inl (e.geometry.streamRead (i := 128) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+828,4,[(.read,reg s 20+128,8)]⟩] s u1 at r0
  rw [h.stream] at r0
  have p1 : u1.pc = a.b.entry + 832 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc]; rfl
  let u2 := inst832 u1
  have r1 := at_inst832 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+832,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry + 836 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have r2 := at_inst836 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+836,4,[]⟩] u2 (inst836 u2) at r2
  have path : Path engine os.profile a.b (lossCountLog a.b) s (inst836 u2) :=
    r0.append (r1.append (r2))
  have branch : ConditionHolds .EQ u2.pstate = decide (flags &&& 255 = 0) := by
    change (((s.mem.read64 (reg s 20+128) &&& 255) == 0)) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  rw [inst836,branch] at path
  by_cases chosen : flags &&& 255 = 0
  · have target : u2.pc+76 = a.b.entry+912 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_pos chosen,chosen,if_true,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : u2.pc+4 = a.b.entry+840 := by rw [p2,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.slot,h.report,h.space,h.live,h.vectors,h.platform⟩⟩

theorem testLoss (e : Loaded l a) (src : DataAt a s 828 q) :
    ∃ t, Path engine os.profile a.b (lossCountLog a.b) s t ∧
      DataAt a t (if q.losses.count = 0 then 912 else 840) q := by
  obtain ⟨t,path,mem,next⟩ := lossCount e src.1 rfl
  have zero := maskedCount (src.words e).losses.count
  simp only [zero] at next
  exact ⟨t,path,src.step next mem⟩

end Quic.StreamOut.ARM64
