import Proofs.QuicFrameCloseARM64DrainFrame
import Proofs.QuicFrameCloseScope
namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 96) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq a.b os]
  exact e.geometry.frameWord (by cases os <;> exact bound) pos

theorem chooseLogScope (e : Loaded load a) : Scoped os.profile a.b (chooseLog a.b) := by
  have len : (a.b.code os.profile).size = 136 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset e.geometry.event (d := 16) (by change 16+8 ≤ 24;decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem connectLogScope (e : Loaded load a) : Scoped os.profile a.b (connectLog a.b) := by
  have len : (a.b.code os.profile).size = 136 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem drainLogScope (e : Loaded load a) : Scoped os.profile a.b (drainLog a.b) := by
  have len : (a.b.code os.profile).size = 136 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem afterDrainLogScope (e : Loaded load a) : Scoped os.profile a.b (afterDrainLog a.b) := by
  have len : (a.b.code os.profile).size = 136 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tooLongLogScope (e : Loaded load a) : Scoped os.profile a.b (tooLongLog a.b) := by
  have len : (a.b.code os.profile).size = 136 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkLengthLogScope (e : Loaded load a) : Scoped os.profile a.b (checkLengthLog a.b) := by
  have len : (a.b.code os.profile).size = 136 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset e.geometry.event (d := 8) (by change 8+8 ≤ 24;decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 88 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 80 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem markLogScope (e : Loaded load a) : Scoped os.profile a.b (markLog a.b) := by
  have len : (a.b.code os.profile).size = 136 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (reasonCell e.geometry)))) ?_
  exact Scoped.empty

theorem shiftLogScope (e : Loaded load a) : Scoped os.profile a.b (shiftLog a.b) := by
  have len : (a.b.code os.profile).size = 136 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem pushLogScope (e : Loaded load a) : Scoped os.profile a.b (pushLog a.b) := by
  have len : (a.b.code os.profile).size = 136 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 0 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 16 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 32 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (localCell e 48 16 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem decoderLogScope (e : Loaded load a) : Scoped os.profile a.b (decoderLog a.b) := by
  have len : (a.b.code os.profile).size = 136 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) : Scoped os.profile a.b (exitLog a.b) := by
  have len : (a.b.code os.profile).size = 136 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 48 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 32 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 16 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 0 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkStatusLogScope (e : Loaded load a) : Scoped os.profile a.b (checkStatusLog a.b) := by
  have len : (a.b.code os.profile).size = 136 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem entryLogScope (e : Loaded load a) : Scoped os.profile a.b (entryLog a.b) :=
  ((pushLogScope e).append (connectLogScope e)).append (decoderLogScope e)

theorem peerLogScope (e : Loaded load a) : Scoped os.profile a.b (peerLog a.b) := by
  apply (chooseLogScope e).append
  split
  · exact shiftLogScope e
  · exact Scoped.empty

theorem acceptLogScope (e : Loaded load a) : Scoped os.profile a.b (acceptLog a.b) :=
  ((markLogScope e).append (peerLogScope e)).append (drainLogScope e)

end Quic.FrameClose.ARM64
