import Expected.QuicDetectLossARM64Checked
import Proofs.QuicPersistentCongestionARM64Equal
import Expected.QuicDetectLossARM64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64Scope
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {off : Nat}

variable {z : Deployment l a}

open Quic.HeapFree.Registered (Access)
variable {i : Nat} {item : Expected.Slot} {rows : List HistoryEntry} {row : HistoryEntry}

theorem check_advanceTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (advanceTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold advanceTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 264 (by decide); simp)

theorem check_ageTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (ageTestTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold ageTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 328 (by decide); simp),
    (by apply siteBound g 332 (by decide); simp)⟩

theorem check_ccLaunchTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (ccLaunchTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold ccLaunchTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 548 (by decide); simp),
    (by apply siteBound g 552 (by decide); simp),
    (by apply siteBound g 556 (by decide); simp)⟩

theorem check_ccStageTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (ccStageTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold ccStageTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 544 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 96 8 (by decide) (by decide)))

theorem check_checkTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (checkTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold checkTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 96 (by decide); simp),
    (by apply siteBound g 100 (by decide); simp)⟩

theorem check_clearTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (clearTrace (buffers a) (spacePtr a)) (5) := by
  have g := e.geometry
  unfold clearTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 72 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 120 8 (by decide) (by decide))))),
    (by apply siteBound g 76 (by decide); simp),
    (by apply siteBound g 80 (by decide); simp),
    (by apply siteBound g 84 (by decide); simp),
    (by apply siteBound g 88 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((space_field a 56 (by decide) (by decide)).area g))⟩

theorem check_compareDeadlineTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (compareDeadlineTrace (buffers a) (spacePtr a)) (3) := by
  have g := e.geometry
  unfold compareDeadlineTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 344 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((space_field a 56 (by decide) (by decide)).area g)),
    (by apply siteBound g 348 (by decide); simp),
    (by apply siteBound g 352 (by decide); simp)⟩

theorem check_compareSpanTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (compareSpanTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold compareSpanTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 492 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 160 8 (by decide) (by decide))))),
    (by apply siteBound g 496 (by decide); simp),
    (by apply siteBound g 500 (by decide); simp)⟩

theorem check_cutoffTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (cutoffTrace (buffers a) a.input.x) (4) := by
  have g := e.geometry
  unfold cutoffTrace
  split
  · apply Fits.raise (m := 3) _ (by decide)
    refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 148 (by decide); rw [List.forall_mem_singleton]; exact Or.inl (a.input.nowField.area g)),
      (by apply siteBound g 152 (by decide); simp),
      (by apply siteBound g 156 (by decide); simp)⟩
  · refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 148 (by decide); rw [List.forall_mem_singleton]; exact Or.inl (a.input.nowField.area g)),
      (by apply siteBound g 152 (by decide); simp),
      (by apply siteBound g 156 (by decide); simp),
      (by apply siteBound g 160 (by decide); simp)⟩

theorem check_dueTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (dueTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold dueTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 336 (by decide); simp),
    (by apply siteBound g 340 (by decide); simp)⟩

theorem check_elicitingBitTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (elicitingBitTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold elicitingBitTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 384 (by decide); simp),
    (by apply siteBound g 388 (by decide); simp)⟩

theorem check_emptySpanTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (emptySpanTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold emptySpanTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 460 (by decide); simp)

theorem check_firstTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (firstTrace (buffers a)) (7) := by
  have g := e.geometry
  unfold firstTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 0 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (by simpa [slot] using frameScope g 0 16 (by decide) (by decide))),
    (by apply siteBound g 4 (by decide); simp),
    (by apply siteBound g 8 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 16 16 (by decide) (by decide))),
    (by apply siteBound g 12 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 32 16 (by decide) (by decide))),
    (by apply siteBound g 16 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 48 16 (by decide) (by decide))),
    (by apply siteBound g 20 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 64 16 (by decide) (by decide))),
    (by apply siteBound g 24 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 80 16 (by decide) (by decide)))⟩

theorem check_flagShiftTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (flagShiftTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold flagShiftTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 364 (by decide); simp)

theorem check_flightBitTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (flightBitTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold flightBitTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 368 (by decide); simp),
    (by apply siteBound g 372 (by decide); simp)⟩

theorem check_floorTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (floorTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold floorTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 136 (by decide); simp),
    (by apply siteBound g 140 (by decide); simp),
    (by apply siteBound g 144 (by decide); simp)⟩

theorem check_gapTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (gapTestTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold gapTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 308 (by decide); simp),
    (by apply siteBound g 312 (by decide); simp),
    (by apply siteBound g 316 (by decide); simp)⟩

theorem check_gateTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (gateTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold gateTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 44 (by decide); simp),
    (by apply siteBound g 48 (by decide); simp)⟩

theorem check_historyWordsTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) :
    Fits os.profile (buffers a) (historyWordsTrace (buffers a) (trailerPtr (buffers a) a.input.ring)) (3) := by
  have g := e.geometry
  unfold historyWordsTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 204 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.trailerFields valid ne).2.area g)),
    (by apply siteBound g 208 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.trailerFields valid ne).1.area g)),
    (by apply siteBound g 212 (by decide); simp)⟩

theorem check_infoTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    Fits os.profile (buffers a) (infoTrace (buffers a) (slotPtr (buffers a) item)) (1) := by
  have g := e.geometry
  unfold infoTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 268 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.slotField valid atSlot 16 (by decide) (by decide)).area g))

theorem check_initTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (initTrace (buffers a)) (4) := by
  have g := e.geometry
  unfold initTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 164 (by decide); simp),
    (by apply siteBound g 168 (by decide); simp),
    (by apply siteBound g 172 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 144 16 (by decide) (by decide))),
    (by apply siteBound g 176 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 160 8 (by decide) (by decide)))⟩

theorem check_liveTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (liveTestTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold liveTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 272 (by decide); simp),
    (by apply siteBound g 276 (by decide); simp)⟩

end Quic.DetectLoss.Machine.ARM64
