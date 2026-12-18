import Proofs.QuicRecordSentScope
import Proofs.QuicRecordSentX86Return

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem return_scope (e : Loaded load a) : Scoped os.profile a.b (exitLog a.b) := by
  have cell69 : inside (a.b.stack os.profile) (a.b.sp - 32) 8 := by
    have eq : a.b.sp - 32 = a.b.fp os.profile + BitVec.ofNat 64 40 := by
      rw [← frame_eq];unfold frameBase;bv_omega
    rw [eq]
    exact Geometry.inStack (e.geometry.frameWord (off := 40) (w := 8)
      (by cases os <;> decide) (by decide))
  have cell70 : inside (a.b.stack os.profile) (a.b.sp - 24) 8 := by
    have eq : a.b.sp - 24 = a.b.fp os.profile + BitVec.ofNat 64 48 := by
      rw [← frame_eq];unfold frameBase;bv_omega
    rw [eq]
    exact Geometry.inStack (e.geometry.frameWord (off := 48) (w := 8)
      (by cases os <;> decide) (by decide))
  have cell71 : inside (a.b.stack os.profile) (a.b.sp - 16) 8 := by
    have eq : a.b.sp - 16 = a.b.fp os.profile + BitVec.ofNat 64 56 := by
      rw [← frame_eq];unfold frameBase;bv_omega
    rw [eq]
    exact Geometry.inStack (e.geometry.frameWord (off := 56) (w := 8)
      (by cases os <;> decide) (by decide))
  have cell72 : inside (a.b.stack os.profile) (a.b.sp - 8) 8 := by
    have eq : a.b.sp - 8 = a.b.fp os.profile + BitVec.ofNat 64 64 := by
      rw [← frame_eq];unfold frameBase;bv_omega
    rw [eq]
    exact Geometry.inStack (e.geometry.frameWord (off := 64) (w := 8)
      (by cases os <;> decide) (by decide))
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 265) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 269) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell69)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 271) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell70)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 273) (w := 1) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell71)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 274) (w := 1) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell72)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 275) (w := 1) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (return_slot e))))) ?_
  exact Scoped.empty

def finalLog (b : Buffers) : List Event :=
  ⟨b.entry + 263, 2, []⟩ :: exitLog b

theorem final_scope (e : Loaded load a) : Scoped os.profile a.b (finalLog a.b) := by
  have size : (a.b.code os.profile).size = 276 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 263) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact return_scope e

theorem finish {m : Bytes} (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (a.b.entry + 263)) :
    ∃ t, Runs a (finalLog a.b) s t ∧ Done a m t := by
  have start := site59 e (c.atPC (off := 263) pc)
  let u := op31c0 s
  have ctrl : Control a m u :=
    ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩
  have next : u.rip = (buffers a).entry + 265 := by
    change s.rip + 2 = _
    rw [pc,BitVec.add_assoc];rfl
  obtain ⟨t,run,h,_⟩ := restore_exit e ctrl next rfl
  have path := start.append run
  simp only [observe,List.cons_append,List.nil_append,pc] at path
  exact ⟨t,path,h⟩

end Quic.RecordSent.X86_64
