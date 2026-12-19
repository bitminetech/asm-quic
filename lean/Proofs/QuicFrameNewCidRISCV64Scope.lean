import Proofs.QuicFrameNewCidScope
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Execute

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 128) (pos : 0 < w) :
    inside (a.b.scratch .linuxRV) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq]
  exact e.geometry.frameWord bound pos

open Quic.HeapAlloc.Registered (inside_offset)

theorem activateLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 4 (activateLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 234) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 72 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 238) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 240) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 244) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 72 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem advanceLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 3 (advanceLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 110) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 114) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem beginLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 4 (beginLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 38) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 80 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 42) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem nonemptyLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (nonemptyLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 46) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem moreTestLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (moreTestLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem idByteLogSafe (e : Loaded load a) {src dst i : Nat} (hi : src + i < a.b.stop) (hd : dst + i < 2520) :
    Safe .linuxRV a.b 4 (idByteLog a.b src dst i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 390) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 394) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := (src + i)) (w := 1) e.geometry.source hi (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 398) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 402) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span (dst + i) 1 (by omega) (by decide))))) ?_
  exact Scoped.empty

theorem tokenByteLogSafe (e : Loaded load a) {src dst i : Nat} (hi : src + i < a.b.stop) (hd : dst + i < 2520) :
    Safe .linuxRV a.b 4 (tokenByteLog a.b src dst i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 422) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 426) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := (src + i)) (w := 1) e.geometry.source hi (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 430) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 434) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span (dst + i) 1 (by omega) (by decide))))) ?_
  exact Scoped.empty

theorem freshSlotLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (freshSlotLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 252) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 254) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem samePromotedLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (samePromotedLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 314) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem replaceSpareLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (replaceSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 336) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem clearLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (clearLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 340) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 342) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 192 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem zeroCIDLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (zeroCIDLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 174) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testFloorLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (testFloorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testSeqLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (testSeqLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testLiveLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (testLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 214) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testBothLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (testBothLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 218) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testSpareLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (testSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 320) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem idStartLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (idStartLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 386) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 388) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tokenStartLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 4 (tokenStartLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 412) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 414) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 418) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 420) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem idTestLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (idTestLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 406) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 408) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tokenTestLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (tokenTestLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 438) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 440) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem currentLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (currentLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 248) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem spareLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (spareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 364) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem loadCheckLengthLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (loadCheckLengthLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 170) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 104 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem loadRetirementLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (loadRetirementLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 178) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 224 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 216 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem loadChoicesLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (loadChoicesLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 190) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 136 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 192 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem duplicateLiveLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (duplicateLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 348) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem duplicateSpareLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (duplicateSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 352) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem emptySpareLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (emptySpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 356) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 358) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipToKeepLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (skipToKeepLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipToLimitLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (skipToLimitLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 362) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipToFillLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (skipToFillLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 318) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem afterClearLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (afterClearLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 346) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testZeroLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (testZeroLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testLimitLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (testLimitLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 150) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem locateLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 3 (locateLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 88 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 122) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 80 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem measureLogSafe (e : Loaded load a) {i : Nat} (hi : i < a.b.stop) :
    Safe .linuxRV a.b 3 (measureLog a.b i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 134) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 138) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 142) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem sequenceOrderLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (sequenceOrderLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 126) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lengthRoomLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (lengthRoomLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 130) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem padLogSafe (e : Loaded load a) {off : Nat} (ho : off+56 ≤ 2520) :
    Safe .linuxRV a.b 5 (padLog a.b off) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 368) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span off 8 (by omega) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 370) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using e.geometry.slot_span (off + 8) 8 (by omega) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 374) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using e.geometry.slot_span (off + 16) 8 (by omega) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 378) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using e.geometry.slot_span (off + 24) 8 (by omega) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 382) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using e.geometry.slot_span (off + 32) 8 (by omega) (by decide))))) ?_
  exact Scoped.empty

theorem leadLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 3 (leadLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 78) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 82) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem appendLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 4 (appendLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 98) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 102) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem raiseFloorLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (raiseFloorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem retireSeqLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (retireSeqLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 210) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem retireLiveLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (retireLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 232) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem retireSpareLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (retireSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 334) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem promote0LogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (promote0Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 258) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 160 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 262) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 104 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote8LogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (promote8Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 266) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 168 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 270) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 112 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote16LogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (promote16Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 274) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 176 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 278) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 120 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote24LogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (promote24Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 282) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 184 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 286) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 128 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote32LogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (promote32Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 290) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 192 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 294) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 136 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote40LogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (promote40Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 298) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 200 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 302) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 144 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote48LogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (promote48Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 306) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 208 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 310) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 152 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem saveFloorLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (saveFloorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 444) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 216 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 446) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 224 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem publishLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (publishLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 458) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (by simpa [Buffers.answer] using inside_offset (d := 0) (w := 8) e.geometry.answer (by change 0+8 ≤ 16; decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 462) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (inside_offset (d := 8) (w := 8) e.geometry.answer (by change 8+8 ≤ 16; decide) (by decide)))))) ?_
  exact Scoped.empty

theorem pushLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 11 (pushLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 0 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 8 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 16 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 24 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 10) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 32 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 40 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 14) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 48 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 56 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 18) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 64 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 72 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem emptyForSeqLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (emptyForSeqLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 202) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem conflictSeqLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (conflictSeqLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 206) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem emptyForLiveLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (emptyForLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 222) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 224) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem conflictLiveLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (conflictLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 228) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem emptyForSpareLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (emptyForSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 324) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 326) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem conflictSpareLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (conflictSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 330) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem leadReadLogSafe (e : Loaded load a) {i : Nat} (hi : i < a.b.stop) :
    Safe .linuxRV a.b 2 (leadReadLog a.b i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 50) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 54) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide))))))) ?_
  exact Scoped.empty

theorem tailReadLogSafe (e : Loaded load a) {i : Nat} (hi : i < a.b.stop) :
    Safe .linuxRV a.b 2 (tailReadLog a.b i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide))))))) ?_
  exact Scoped.empty

theorem readyLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (readyLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 166) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 12 (exitLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 472) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 0 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 474) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 8 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 476) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 16 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 478) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 24 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 480) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 32 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 482) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 40 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 484) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 48 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 486) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 56 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 488) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 64 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 490) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 72 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 492) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 494) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem roomLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (roomLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem acceptedLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (acceptedLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 448) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 450) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem protocolErrorLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 2 (protocolErrorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 452) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 454) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem limitErrorLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 1 (limitErrorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 456) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem successLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 14 (successLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 466) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 468) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 472) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 0 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 474) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 8 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 476) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 16 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 478) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 24 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 480) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 32 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 482) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 40 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 484) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 48 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 486) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 56 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 488) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 64 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 490) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 72 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 492) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 494) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem invalidLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 13 (invalidLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 470) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 472) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 0 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 474) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 8 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 476) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 16 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 478) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 24 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 480) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 32 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 482) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 40 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 484) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 48 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 486) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 56 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 488) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 64 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 490) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 72 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 492) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 494) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem saveLogSafe (e : Loaded load a) {n : Nat} (hn : n ≤ 3) :
    Safe .linuxRV a.b 2 (saveLog a.b n) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 106) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((e.geometry.args_fit (8*n) (by omega) (by omega)).write))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem totalLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 3 (totalLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 154) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 158) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 162) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unpackLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 6 (unpackLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 22) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 26) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (by simpa [Buffers.input] using inside_offset (d := 0) (w := 8) e.geometry.input (by change 0+8 ≤ 32; decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (inside_offset (d := 8) (w := 8) e.geometry.input (by change 8+8 ≤ 32; decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (inside_offset (d := 16) (w := 8) e.geometry.input (by change 16+8 ≤ 32; decide) (by decide)))))) ?_
  exact Scoped.empty

theorem widthLogSafe (e : Loaded load a) :
    Safe .linuxRV a.b 4 (widthLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code .linuxRV).size = 498 := rfl
  refine Scoped.cons (e.geometry.observed (d := 58) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 62) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.FrameNewCid.RISCV64
