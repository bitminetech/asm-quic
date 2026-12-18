import Proofs.QuicRecordSentScope
import Proofs.QuicRecordSentARM64Return

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


theorem return_scope (e : Loaded load a) : Scoped os.profile a.b (exitLog a.b) := by
  have cell67 : inside (a.b.stack os.profile) (frameBase a.b + 48) 16 := by
    rw [frame_eq a.b os]
    exact Geometry.inStack (e.geometry.frameWord (off := 48) (w := 16)
      (by cases os <;> decide) (by decide))
  have cell68 : inside (a.b.stack os.profile) (frameBase a.b + 32) 16 := by
    rw [frame_eq a.b os]
    exact Geometry.inStack (e.geometry.frameWord (off := 32) (w := 16)
      (by cases os <;> decide) (by decide))
  have cell69 : inside (a.b.stack os.profile) (frameBase a.b + 16) 16 := by
    rw [frame_eq a.b os]
    exact Geometry.inStack (e.geometry.frameWord (off := 16) (w := 16)
      (by cases os <;> decide) (by decide))
  have cell70 : inside (a.b.stack os.profile) (frameBase a.b + 0) 16 := by
    rw [frame_eq a.b os]
    exact Geometry.inStack (e.geometry.frameWord (off := 0) (w := 16)
      (by cases os <;> decide) (by decide))
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 236) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell67)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 240) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell68)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 244) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell69)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 248) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell70)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 252) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def finalLog (b : Buffers) : List Event :=
  ⟨b.entry + 232, 4, []⟩ :: exitLog b

theorem final_scope (e : Loaded load a) : Scoped os.profile a.b (finalLog a.b) := by
  have size : (a.b.code os.profile).size = 256 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 232) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact return_scope e

theorem finish {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (a.b.entry + 232)) :
    ∃ t, Runs a (finalLog a.b) s t ∧ Done a m t := by
  have start := site58 e (c.atPC (off := 232) pc)
  let u := opd2800000 s
  have ctrl : Control a m u :=
    ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,
      ⟨c.reserved.1,c.reserved.2.1,c.reserved.2.2.1,c.reserved.2.2.2.1,c.reserved.2.2.2.2.1,c.reserved.2.2.2.2.2⟩,c.sp,c.state,c.request,c.conn⟩
  have next : u.pc = (buffers a).entry + 236 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  obtain ⟨t,run,h,_⟩ := restore_exit e ctrl next rfl
  exact ⟨t,start.append run,h⟩

end Quic.RecordSent.ARM64
