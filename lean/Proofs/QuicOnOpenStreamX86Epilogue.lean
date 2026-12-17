import Proofs.QuicOnOpenStreamX86Plan

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem return_scope (e : Loaded load a) : Scoped os.profile a.b (exitLog a.b) := by
  have size : (a.b.code os.profile).size = 188 := by cases os <;> rfl
  have cell48 : inside (a.b.stack os.profile) (a.b.sp - 16) 8 := by
    have eq : a.b.sp - 16 = a.b.fp os.profile + BitVec.ofNat 64 72 := by
      rw [← frame_eq]; unfold frameBase; bv_omega
    rw [eq]
    exact Geometry.inStack (e.geometry.frameWord (off := 72) (w := 8)
      (by cases os <;> decide) (by decide))
  have cell49 : inside (a.b.stack os.profile) (a.b.sp - 8) 8 := by
    have eq : a.b.sp - 8 = a.b.fp os.profile + BitVec.ofNat 64 80 := by
      rw [← frame_eq]; unfold frameBase; bv_omega
    rw [eq]
    exact Geometry.inStack (e.geometry.frameWord (off := 80) (w := 8)
      (by cases os <;> decide) (by decide))
  refine Scoped.cons (e.geometry.observed (d := 181) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 185) (w := 1) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell48)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 186) (w := 1) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell49)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 187) (w := 1) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (return_slot e))))) ?_
  exact Scoped.empty

end Quic.OnOpenStream.X86_64
