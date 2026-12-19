import Proofs.QuicFrameNewCidScope
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Execute

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)
theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 112) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq a.b os]
  exact e.geometry.frameWord (by cases os <;> exact bound) pos

open Quic.HeapAlloc.Registered (inside_offset)

theorem activateLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (activateLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 328) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 72 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 332) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 336) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 72 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem advanceLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (advanceLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem beginLogSafe (e : Loaded load a) :
    Safe os.profile a.b 4 (beginLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 64 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem nonemptyLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (nonemptyLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem moreTestLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (moreTestLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem idByteLogSafe (e : Loaded load a) {src dst i : Nat} (hi : src + i < a.b.stop) (hd : dst + i < 2520) :
    Safe os.profile a.b 2 (idByteLog a.b src dst i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 504) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := (src + i)) (w := 1) e.geometry.source hi (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 508) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span (dst + i) 1 (by omega) (by decide))))) ?_
  exact Scoped.empty

theorem tokenByteLogSafe (e : Loaded load a) {src dst i : Nat} (hi : src + i < a.b.stop) (hd : dst + i < 2520) :
    Safe os.profile a.b 2 (tokenByteLog a.b src dst i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 540) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := (src + i)) (w := 1) e.geometry.source hi (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 544) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span (dst + i) 1 (by omega) (by decide))))) ?_
  exact Scoped.empty

theorem freshSlotLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (freshSlotLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 344) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 348) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem samePromotedLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (samePromotedLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 384) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 388) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem replaceSpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (replaceSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 424) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 428) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem clearLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (clearLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 432) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 436) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 192 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem zeroCIDLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (zeroCIDLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 228) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testFloorLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (testFloorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 240) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 244) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testSeqLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (testSeqLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 260) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 264) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testLiveLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (testLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 292) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 296) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testBothLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (testBothLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 300) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 304) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testSpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (testSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 396) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 400) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem idStartLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (idStartLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 496) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 500) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tokenStartLogSafe (e : Loaded load a) :
    Safe os.profile a.b 4 (tokenStartLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 524) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 528) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 532) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 536) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem idTestLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (idTestLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 512) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 516) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 520) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tokenTestLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (tokenTestLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 548) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 552) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 556) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem currentLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (currentLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 340) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem spareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (spareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 472) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem loadCheckLengthLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (loadCheckLengthLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 224) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 104 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem loadRetirementLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (loadRetirementLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 232) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 224 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 236) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 216 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem loadChoicesLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (loadChoicesLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 252) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 136 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 256) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 192 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem duplicateLiveLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (duplicateLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 444) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 448) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem duplicateSpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (duplicateSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 452) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 456) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem emptySpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (emptySpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 460) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 464) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipToKeepLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (skipToKeepLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 288) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipToLimitLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (skipToLimitLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 468) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipToFillLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (skipToFillLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 392) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem afterClearLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (afterClearLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 440) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testZeroLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (testZeroLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testLimitLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (testLimitLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem locateLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (locateLog os a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 72 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 64 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem measureLogSafe (e : Loaded load a) {i : Nat} (hi : i < a.b.stop) :
    Safe os.profile a.b 2 (measureLog a.b i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem sequenceOrderLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (sequenceOrderLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lengthRoomLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (lengthRoomLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem padLogSafe (e : Loaded load a) {off : Nat} (ho : off+56 ≤ 2520) :
    Safe os.profile a.b 5 (padLog a.b off) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 476) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span off 8 (by omega) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 480) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using e.geometry.slot_span (off + 8) 8 (by omega) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 484) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using e.geometry.slot_span (off + 16) 8 (by omega) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 488) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using e.geometry.slot_span (off + 24) 8 (by omega) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 492) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using e.geometry.slot_span (off + 32) 8 (by omega) (by decide))))) ?_
  exact Scoped.empty

theorem leadLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (leadLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem appendLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (appendLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem raiseFloorLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (raiseFloorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 248) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem retireSeqLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (retireSeqLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 284) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem retireLiveLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (retireLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 324) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem retireSpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (retireSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 420) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem promote0LogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (promote0Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 352) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 160 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 356) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 104 16 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote16LogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (promote16Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 360) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 176 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 364) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 120 16 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote32LogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (promote32Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 368) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 192 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 372) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 136 16 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote48LogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (promote48Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 376) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 208 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 380) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 152 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem saveFloorLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (saveFloorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 560) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 216 16 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem publishLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (publishLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 584) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (by simpa [Buffers.answer] using inside_offset (d := 0) (w := 16) e.geometry.answer (by change 0+16 ≤ 16; decide) (by decide)))))) ?_
  exact Scoped.empty

theorem pushLogSafe (e : Loaded load a) :
    Safe os.profile a.b 5 (pushLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 0 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 16 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 32 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 48 16 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem emptyForSeqLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (emptyForSeqLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 268) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 272) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem conflictSeqLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (conflictSeqLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 276) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 280) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem emptyForLiveLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (emptyForLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 308) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 312) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem conflictLiveLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (conflictLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 316) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 320) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem emptyForSpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (emptyForSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 404) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 408) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem conflictSpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (conflictSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 412) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 416) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem leadReadLogSafe (e : Loaded load a) {i : Nat} (hi : i < a.b.stop) :
    Safe os.profile a.b 1 (leadReadLog a.b i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide))))))) ?_
  exact Scoped.empty

theorem tailReadLogSafe (e : Loaded load a) {i : Nat} (hi : i < a.b.stop) :
    Safe os.profile a.b 1 (tailReadLog a.b i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide))))))) ?_
  exact Scoped.empty

theorem readyLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (readyLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitLogSafe (e : Loaded load a) :
    Safe os.profile a.b 5 (exitLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 600) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 48 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 604) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 32 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 608) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 16 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 612) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 0 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 616) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem roomLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (roomLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem acceptedLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (acceptedLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 564) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 568) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem protocolErrorLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (protocolErrorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 572) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 576) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem limitErrorLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (limitErrorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 580) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem successLogSafe (e : Loaded load a) :
    Safe os.profile a.b 7 (successLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 588) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 592) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 600) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 48 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 604) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 32 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 608) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 16 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 612) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 0 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 616) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem invalidLogSafe (e : Loaded load a) :
    Safe os.profile a.b 6 (invalidLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 596) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 600) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 48 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 604) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 32 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 608) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 16 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 612) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 0 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 616) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem saveLogSafe (e : Loaded load a) {n : Nat} (hn : n ≤ 3) :
    Safe os.profile a.b 2 (saveLog os a.b n) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((e.geometry.args_fit (8*n) (by omega) (by omega)).write))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem totalLogSafe (e : Loaded load a) :
    Safe os.profile a.b 4 (totalLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unpackLogSafe (e : Loaded load a) :
    Safe os.profile a.b 5 (unpackLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (by simpa [Buffers.input] using inside_offset (d := 0) (w := 16) e.geometry.input (by change 0+16 ≤ 32; decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (inside_offset (d := 16) (w := 8) e.geometry.input (by change 16+8 ≤ 32; decide) (by decide)))))) ?_
  exact Scoped.empty

theorem widthLogSafe (e : Loaded load a) :
    Safe os.profile a.b 4 (widthLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 620 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.FrameNewCid.ARM64
