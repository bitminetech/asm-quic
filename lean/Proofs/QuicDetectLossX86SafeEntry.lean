import Expected.QuicDetectLossX86Checked
import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86Scope
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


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
  exact (by apply siteBound g 340 5 (by decide) (by decide); rw [List.forall_mem_cons,List.forall_mem_singleton]; exact ⟨Or.inr (Or.inr (g.stack_read (frameScope g 8 8 (by decide) (by decide)))),Or.inr (frameScope g 8 8 (by decide) (by decide))⟩)

theorem check_ageTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (ageTestTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold ageTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 411 4 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (by simpa [slot] using frameScope g 0 8 (by decide) (by decide))))),
    (by apply siteBound g 415 2 (by decide) (by decide); simp)⟩

theorem check_ccLaunchTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (ccLaunchTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold ccLaunchTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 644 3 (by decide) (by decide); simp),
    (by apply siteBound g 647 5 (by decide) (by decide); simp),
    (by apply siteBound g 652 7 (by decide) (by decide); simp)⟩

theorem check_ccStageTrace (_e : Loaded l a) :
    Fits os.profile (buffers a) (ccStageTrace (buffers a)) (0) := Fits.empty

theorem check_checkTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (checkTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold checkTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 91 4 (by decide) (by decide); simp),
    (by apply siteBound g 95 6 (by decide) (by decide); simp)⟩

theorem check_clearTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (clearTrace (buffers a) (spacePtr a)) (4) := by
  have g := e.geometry
  unfold clearTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 60 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 56 8 (by decide) (by decide))))),
    (by apply siteBound g 65 4 (by decide) (by decide); simp),
    (by apply siteBound g 69 3 (by decide) (by decide); simp),
    (by apply siteBound g 72 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((space_field a 56 (by decide) (by decide)).area g))⟩

theorem check_compareDeadlineTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (compareDeadlineTrace (buffers a) (spacePtr a)) (2) := by
  have g := e.geometry
  unfold compareDeadlineTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 426 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((space_field a 56 (by decide) (by decide)).area g)),
    (by apply siteBound g 431 6 (by decide) (by decide); simp)⟩

theorem check_compareSpanTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (compareSpanTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold compareSpanTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 578 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 96 8 (by decide) (by decide))))),
    (by apply siteBound g 583 2 (by decide) (by decide); simp)⟩

theorem check_cutoffTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (cutoffTrace (buffers a) a.input.x) (4) := by
  have g := e.geometry
  unfold cutoffTrace
  split
  · apply Fits.raise (m := 3) _ (by decide)
    refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 159 7 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl (a.input.nowField.area g)),
      (by apply siteBound g 166 3 (by decide) (by decide); simp),
      (by apply siteBound g 169 2 (by decide) (by decide); simp)⟩
  · refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 159 7 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl (a.input.nowField.area g)),
      (by apply siteBound g 166 3 (by decide) (by decide); simp),
      (by apply siteBound g 169 2 (by decide) (by decide); simp),
      (by apply siteBound g 171 7 (by decide) (by decide); simp)⟩

theorem check_dueTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (dueTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold dueTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 417 3 (by decide) (by decide); simp),
    (by apply siteBound g 420 6 (by decide) (by decide); simp)⟩

theorem check_elicitingBitTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (elicitingBitTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold elicitingBitTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 468 3 (by decide) (by decide); simp),
    (by apply siteBound g 471 2 (by decide) (by decide); simp)⟩

theorem check_emptySpanTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (emptySpanTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold emptySpanTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 542 3 (by decide) (by decide); simp),
    (by apply siteBound g 545 2 (by decide) (by decide); simp)⟩

theorem check_firstTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (firstTrace (buffers a)) (7) := by
  have g := e.geometry
  unfold firstTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 0 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 160 8 (by decide) (by decide))),
    (by apply siteBound g 1 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 152 8 (by decide) (by decide))),
    (by apply siteBound g 2 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 144 8 (by decide) (by decide))),
    (by apply siteBound g 4 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 136 8 (by decide) (by decide))),
    (by apply siteBound g 6 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 128 8 (by decide) (by decide))),
    (by apply siteBound g 8 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 120 8 (by decide) (by decide))),
    (by apply siteBound g 10 4 (by decide) (by decide); simp)⟩

theorem check_flagShiftTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (flagShiftTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold flagShiftTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 447 4 (by decide) (by decide); simp)

theorem check_flightBitTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (flightBitTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold flightBitTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 451 3 (by decide) (by decide); simp),
    (by apply siteBound g 454 2 (by decide) (by decide); simp)⟩

theorem check_floorTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (floorTrace (buffers a) a.input.x) (3) := by
  have g := e.geometry
  unfold floorTrace
  split
  · apply Fits.raise (m := 2) _ (by decide)
    refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 144 7 (by decide) (by decide); simp),
      (by apply siteBound g 151 2 (by decide) (by decide); simp)⟩
  · refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 144 7 (by decide) (by decide); simp),
      (by apply siteBound g 151 2 (by decide) (by decide); simp),
      (by apply siteBound g 153 6 (by decide) (by decide); simp)⟩

theorem check_gapTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (gapTestTrace (buffers a)) (4) := by
  have g := e.geometry
  unfold gapTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 390 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 16 8 (by decide) (by decide))))),
    (by apply siteBound g 395 3 (by decide) (by decide); simp),
    (by apply siteBound g 398 4 (by decide) (by decide); simp),
    (by apply siteBound g 402 2 (by decide) (by decide); simp)⟩

theorem check_gateTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (gateTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold gateTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 27 4 (by decide) (by decide); simp),
    (by apply siteBound g 31 6 (by decide) (by decide); simp)⟩

theorem check_historyWordsTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) :
    Fits os.profile (buffers a) (historyWordsTrace (buffers a) (trailerPtr (buffers a) a.input.ring)) (2) := by
  have g := e.geometry
  unfold historyWordsTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 280 3 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.trailerFields valid ne).1.area g)),
    (by apply siteBound g 283 3 (by decide) (by decide); simp)⟩

theorem check_infoTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    Fits os.profile (buffers a) (infoTrace (buffers a) (slotPtr (buffers a) item)) (1) := by
  have g := e.geometry
  unfold infoTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 345 4 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.slotField valid atSlot 16 (by decide) (by decide)).area g))

theorem check_initTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (initTrace (buffers a)) (7) := by
  have g := e.geometry
  unfold initTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 178 4 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (by simpa [slot] using frameScope g 0 8 (by decide) (by decide))),
    (by apply siteBound g 182 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 24 8 (by decide) (by decide))),
    (by apply siteBound g 191 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 8 8 (by decide) (by decide))),
    (by apply siteBound g 200 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 80 8 (by decide) (by decide))),
    (by apply siteBound g 209 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 88 8 (by decide) (by decide))),
    (by apply siteBound g 218 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 96 8 (by decide) (by decide))),
    (by apply siteBound g 227 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 72 8 (by decide) (by decide)))⟩

theorem check_liveTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (liveTestTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold liveTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 349 7 (by decide) (by decide); simp),
    (by apply siteBound g 356 2 (by decide) (by decide); simp)⟩

end Quic.DetectLoss.Machine.X86_64
