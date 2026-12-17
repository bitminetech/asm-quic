import Proofs.QuicOnOpenStreamARM64Plan

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem return_scope (e : Loaded load a) : Scoped os.profile a.b (exitLog a.b) := by
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  have cell44 : inside (a.b.stack os.profile) (frameBase a.b + 48) 16 := by
    rw [frame_eq a.b os]
    exact Geometry.inStack (e.geometry.frameWord (off := 48) (w := 16)
      (by cases os <;> decide) (by decide))
  have cell45 : inside (a.b.stack os.profile) (frameBase a.b + 32) 16 := by
    rw [frame_eq a.b os]
    exact Geometry.inStack (e.geometry.frameWord (off := 32) (w := 16)
      (by cases os <;> decide) (by decide))
  have cell46 : inside (a.b.stack os.profile) (frameBase a.b + 16) 16 := by
    rw [frame_eq a.b os]
    exact Geometry.inStack (e.geometry.frameWord (off := 16) (w := 16)
      (by cases os <;> decide) (by decide))
  have cell47 : inside (a.b.stack os.profile) (frameBase a.b + 0) 16 := by
    rw [frame_eq a.b os]
    exact Geometry.inStack (e.geometry.frameWord (off := 0) (w := 16)
      (by cases os <;> decide) (by decide))
  refine Scoped.cons (e.geometry.observed (d := 176) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell44)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 180) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell45)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell46)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 188) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr cell47)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 192) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.OnOpenStream.ARM64
