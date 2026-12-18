import Proofs.QuicOnMaxStreamDataARM64Raise
import Proofs.QuicOnMaxStreamDataScope


namespace Quic.OnMaxStreamData.ARM64

open Arm64
open Quic.Baseline Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (subinside)
theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 96) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq a.b os]
  exact e.geometry.frameWord (by cases os <;> exact bound) pos

theorem pushLogScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have len : (a.b.code os.profile).size = 100 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 0 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 16 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 32 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 48 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 64 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 80 16 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem issueLogScope (e : Loaded load a) :
    Scoped os.profile a.b (issueLog a.b) := by
  have len : (a.b.code os.profile).size = 100 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl e.geometry.maximum.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkLogScope (e : Loaded load a) :
    Scoped os.profile a.b (checkLog a.b) := by
  have len : (a.b.code os.profile).size = 100 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr e.geometry.answerWords.2.1))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem raiseLogScope (e : Loaded load a) (nz : (resolved a.input).offset ≠ 0) :
    Scoped os.profile a.b (raiseLog a.b (location a.input)) := by
  have len : (a.b.code os.profile).size = 100 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz).scope)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (field a.input e.geometry nz).scope)))) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have len : (a.b.code os.profile).size = 100 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack os.profile a.b) (localCell e 80 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack os.profile a.b) (localCell e 64 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack os.profile a.b) (localCell e 48 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack os.profile a.b) (localCell e 32 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack os.profile a.b) (localCell e 16 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (subinside (Geometry.scratchStack os.profile a.b) (localCell e 0 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.OnMaxStreamData.ARM64
