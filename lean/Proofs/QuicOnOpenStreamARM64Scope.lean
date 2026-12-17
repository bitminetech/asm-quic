import Proofs.QuicOnOpenStreamARM64Exit
import Proofs.QuicOnOpenStreamScope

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

theorem entry_scope (e : Loaded load a) : Scoped os.profile a.b (entryLog a.b) := by
  have g := e.geometry
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  have frameSize : Registered.frame os.profile = 144 := by cases os <;> rfl
  have w0 : inside (a.b.scratch os.profile) (frameBase a.b + 0) 16 := by
    rw [frame_eq _ os]
    exact g.frameWord (off := 0) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 0) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr w0))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  have w2 : inside (a.b.scratch os.profile) (frameBase a.b + 16) 16 := by
    rw [frame_eq _ os]
    exact g.frameWord (off := 16) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr w2))) ?_
  have w3 : inside (a.b.scratch os.profile) (frameBase a.b + 32) 16 := by
    rw [frame_eq _ os]
    exact g.frameWord (off := 32) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr w3))) ?_
  have w4 : inside (a.b.scratch os.profile) (frameBase a.b + 48) 16 := by
    rw [frame_eq _ os]
    exact g.frameWord (off := 48) (by rw [frameSize];decide) (by decide)
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr w4))) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 28) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 40) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.OnOpenStream.ARM64
