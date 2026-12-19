import Proofs.QuicFrameNewCidScope
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Execute

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.X86_64 (carry)
theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 120) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq a.b os]
  exact e.geometry.frameWord (by cases os <;> exact bound) pos

theorem pushed (e : Loaded load a) (d : Nat) (fit : 8 ≤ d) (hi : d ≤ 120) :
    inside (a.b.scratch os.profile) (a.b.sp - BitVec.ofNat 64 d) 8 := by
  have addr : a.b.sp - BitVec.ofNat 64 d = frameBase a.b + BitVec.ofNat 64 (120-d) := by
    unfold frameBase
    have eq : BitVec.ofNat 64 d + BitVec.ofNat 64 (120-d) = 120 := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le (show d ≤ 120 by omega)]; rfl
    rw [← eq]; bv_omega
  rw [addr]
  exact localCell e _ _ (by omega) (by decide)

open Quic.HeapAlloc.Registered (inside_offset)

theorem activateLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (activateLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 344) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 72 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 348) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 354) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 72 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem advanceLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (advanceLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 132) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 135) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 139) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem beginLogSafe (e : Loaded load a) :
    Safe os.profile a.b 4 (beginLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 30) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (localCell e 32 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 35) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 38) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 43) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem nonemptyLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (nonemptyLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 49) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem moreTestLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (moreTestLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 103) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 106) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem idByteLogSafe (e : Loaded load a) {src dst i : Nat} (hi : src + i < a.b.stop) (hd : dst + i < 2520) :
    Safe os.profile a.b 2 (idByteLog a.b src dst i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 569) (w := 6) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := (src + i)) (w := 1) e.geometry.source hi (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 575) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span (dst + i) 1 (by omega) (by decide))))) ?_
  exact Scoped.empty

theorem tokenByteLogSafe (e : Loaded load a) {src dst i : Nat} (hi : src + i < a.b.stop) (hd : dst + i < 2520) :
    Safe os.profile a.b 2 (tokenByteLog a.b src dst i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 608) (w := 6) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := (src + i)) (w := 1) e.geometry.source hi (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 614) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span (dst + i) 1 (by omega) (by decide))))) ?_
  exact Scoped.empty

theorem freshSlotLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (freshSlotLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 362) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 366) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem samePromotedLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (samePromotedLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 448) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 451) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem replaceSpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (replaceSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 478) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 481) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem clearLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (clearLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 483) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 490) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 192 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem zeroCIDLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (zeroCIDLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 235) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 238) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testFloorLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (testFloorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 258) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 261) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testSeqLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (testSeqLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 280) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 283) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testLiveLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (testLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 308) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 311) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testBothLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (testBothLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 317) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 320) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testSpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (testSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 455) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 458) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem idStartLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (idStartLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 558) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 562) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tokenStartLogSafe (e : Loaded load a) :
    Safe os.profile a.b 4 (tokenStartLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 587) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 590) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 594) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 601) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem idTestLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (idTestLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 579) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 582) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 585) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tokenTestLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (tokenTestLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 618) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 621) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 624) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem currentLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (currentLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 358) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem spareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (spareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 520) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem loadCheckLengthLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (loadCheckLengthLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 231) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 104 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem loadRetirementLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (loadRetirementLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 244) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 224 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 251) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 216 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem loadChoicesLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (loadChoicesLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 266) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 136 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 273) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 192 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem duplicateLiveLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (duplicateLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 499) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 502) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem duplicateSpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (duplicateSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 504) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 507) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem emptySpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (emptySpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 509) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 513) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipToKeepLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (skipToKeepLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 303) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipToLimitLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (skipToLimitLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 515) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem skipToFillLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (skipToFillLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 453) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem afterClearLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (afterClearLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 497) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testZeroLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (testZeroLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 181) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem testLimitLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (testLimitLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 190) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 197) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem locateLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (locateLog os a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 141) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 40 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 146) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (localCell e 32 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 151) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem measureLogSafe (e : Loaded load a) {i : Nat} (hi : i < a.b.stop) :
    Safe os.profile a.b 2 (measureLog a.b i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 6) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 178) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem sequenceOrderLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (sequenceOrderLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 154) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 157) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lengthRoomLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (lengthRoomLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 163) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 166) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem padLogSafe (e : Loaded load a) {off : Nat} (ho : off+56 ≤ 2520) :
    Safe os.profile a.b 5 (padLog a.b off) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 527) (w := 3) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span off 8 (by omega) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 530) (w := 8) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using e.geometry.slot_span (off + 8) 8 (by omega) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 538) (w := 8) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using e.geometry.slot_span (off + 16) 8 (by omega) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 546) (w := 8) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using e.geometry.slot_span (off + 24) 8 (by omega) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 554) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (by simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using e.geometry.slot_span (off + 32) 8 (by omega) (by decide))))) ?_
  exact Scoped.empty

theorem leadLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (leadLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 93) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem appendLogSafe (e : Loaded load a) :
    Safe os.profile a.b 3 (appendLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 117) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 123) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem raiseFloorLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (raiseFloorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 263) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem retireSeqLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (retireSeqLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 300) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem retireLiveLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (retireLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 341) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem retireSpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (retireSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 475) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem promote0LogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (promote0Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 372) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 160 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 379) (w := 3) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 104 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote8LogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (promote8Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 382) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 168 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 389) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 112 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote16LogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (promote16Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 393) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 176 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 400) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 120 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote24LogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (promote24Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 404) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 184 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 411) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 128 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote32LogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (promote32Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 415) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 192 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 422) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 136 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote40LogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (promote40Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 426) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 200 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 433) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 144 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem promote48LogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (promote48Log a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 437) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 208 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 444) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 152 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem saveFloorLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (saveFloorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 626) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 216 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 633) (w := 7) (by rw [len];decide) (by decide) (singleAccess (.inl (e.geometry.slot_span 224 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem publishLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (publishLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 665) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (by simpa [Buffers.answer] using inside_offset (d := 0) (w := 8) e.geometry.answer (by change 0+8 ≤ 16; decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 669) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (inside_offset (d := 8) (w := 8) e.geometry.answer (by change 8+8 ≤ 16; decide) (by decide)))))) ?_
  exact Scoped.empty

theorem pushLogSafe (e : Loaded load a) :
    Safe os.profile a.b 4 (pushLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 1) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 24 (by decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (pushed e 32 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem emptyForSeqLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (emptyForSeqLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 285) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 289) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem conflictSeqLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (conflictSeqLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 291) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 294) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem emptyForLiveLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (emptyForLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 326) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 330) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem conflictLiveLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (conflictLiveLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 332) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 335) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem emptyForSpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (emptyForSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 460) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 464) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem conflictSpareLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (conflictSpareLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 466) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 469) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem leadReadLogSafe (e : Loaded load a) {i : Nat} (hi : i < a.b.stop) :
    Safe os.profile a.b 1 (leadReadLog a.b i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 58) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide))))))) ?_
  exact Scoped.empty

theorem tailReadLogSafe (e : Loaded load a) {i : Nat} (hi : i < a.b.stop) :
    Safe os.profile a.b 2 (tailReadLog a.b i) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inl (inside_offset (d := i) (w := 1) e.geometry.source hi (by decide))))))) ?_
  exact Scoped.empty

theorem readyLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (readyLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 225) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 228) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitLogSafe (e : Loaded load a) :
    Safe os.profile a.b 6 (exitLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 690) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 694) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (pushed e 32 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 696) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (pushed e 24 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 698) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (pushed e 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 699) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (pushed e 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 700) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (return_slot e)))))) ?_
  exact Scoped.empty

theorem roomLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (roomLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 87) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem acceptedLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (acceptedLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 640) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 647) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem protocolErrorLogSafe (e : Loaded load a) :
    Safe os.profile a.b 2 (protocolErrorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 649) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 656) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem limitErrorLogSafe (e : Loaded load a) :
    Safe os.profile a.b 1 (limitErrorLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 658) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem successLogSafe (e : Loaded load a) :
    Safe os.profile a.b 8 (successLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 674) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 681) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 690) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 694) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (pushed e 32 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 696) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (pushed e 24 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 698) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (pushed e 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 699) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (pushed e 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 700) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (return_slot e)))))) ?_
  exact Scoped.empty

theorem invalidLogSafe (e : Loaded load a) :
    Safe os.profile a.b 7 (invalidLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 683) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 690) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 694) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (pushed e 32 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 696) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (pushed e 24 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 698) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (pushed e 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 699) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (Geometry.inStack (pushed e 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 700) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (.inr (return_slot e)))))) ?_
  exact Scoped.empty

theorem saveLogSafe (e : Loaded load a) {n : Nat} (hn : n ≤ 3) :
    Safe os.profile a.b 2 (saveLog os a.b n) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 125) (w := 3) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr ((e.geometry.args_fit (8*n) (by omega) (by omega)).write))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem totalLogSafe (e : Loaded load a) :
    Safe os.profile a.b 5 (totalLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 206) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 209) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 216) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 219) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unpackLogSafe (e : Loaded load a) :
    Safe os.profile a.b 7 (unpackLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 6) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 10) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 13) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 19) (w := 3) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (by simpa [Buffers.input] using inside_offset (d := 0) (w := 8) e.geometry.input (by change 0+8 ≤ 32; decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 22) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (inside_offset (d := 8) (w := 8) e.geometry.input (by change 8+8 ≤ 32; decide) (by decide)))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 26) (w := 4) (by rw [len];decide) (by decide) (singleAccess (.inr (.inl (inside_offset (d := 16) (w := 8) e.geometry.input (by change 16+8 ≤ 32; decide) (by decide)))))) ?_
  exact Scoped.empty

theorem widthLogSafe (e : Loaded load a) :
    Safe os.profile a.b 6 (widthLog a.b) := by
  refine ⟨?_,Nat.le_refl _⟩
  have len : (a.b.code os.profile).size = 701 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 63) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 66) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 69) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 75) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 78) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 81) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty


end Quic.FrameNewCid.X86_64
