import Expected.QuicDetectLossRISCV64Checked
import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64Scope
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

variable {z : Deployment l a}

open Quic.HeapFree.Registered (Access)
variable {i : Nat} {item : Expected.Slot} {rows : List HistoryEntry} {row : HistoryEntry}

theorem check_advanceTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (advanceTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold advanceTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 226 (by decide); simp)

theorem check_ageTestTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (ageTestTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold ageTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 284 (by decide); simp)

theorem check_ccLaunchTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (ccLaunchTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold ccLaunchTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 454 (by decide); simp),
    (by apply siteBound g 456 (by decide); simp),
    (by apply siteBound g 458 (by decide); simp)⟩

theorem check_ccStageTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (ccStageTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold ccStageTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 452 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 112 8 (by decide) (by decide)))

theorem check_checkTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (checkTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold checkTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 72 (by decide); simp),
    (by apply siteBound g 74 (by decide); simp)⟩

theorem check_clearTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (clearTrace (buffers a) (spacePtr a)) (5) := by
  have g := e.geometry
  unfold clearTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 56 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 136 8 (by decide) (by decide))))),
    (by apply siteBound g 58 (by decide); simp),
    (by apply siteBound g 60 (by decide); simp),
    (by apply siteBound g 62 (by decide); simp),
    (by apply siteBound g 64 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((space_field a 56 (by decide) (by decide)).area g))⟩

theorem check_compareDeadlineTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (compareDeadlineTrace (buffers a) (spacePtr a)) (2) := by
  have g := e.geometry
  unfold compareDeadlineTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 296 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((space_field a 56 (by decide) (by decide)).area g)),
    (by apply siteBound g 300 (by decide); simp)⟩

theorem check_compareSpanTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (compareSpanTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold compareSpanTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 416 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 176 8 (by decide) (by decide))))),
    (by apply siteBound g 418 (by decide); simp)⟩

theorem check_cutoffTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (cutoffTrace (buffers a) a.input.x) (4) := by
  have g := e.geometry
  unfold cutoffTrace
  split
  · apply Fits.raise (m := 3) _ (by decide)
    refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 124 (by decide); rw [List.forall_mem_singleton]; exact Or.inl (a.input.nowField.area g)),
      (by apply siteBound g 128 (by decide); simp),
      (by apply siteBound g 132 (by decide); simp)⟩
  · refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 124 (by decide); rw [List.forall_mem_singleton]; exact Or.inl (a.input.nowField.area g)),
      (by apply siteBound g 128 (by decide); simp),
      (by apply siteBound g 132 (by decide); simp),
      (by apply siteBound g 136 (by decide); simp)⟩

theorem check_dueTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (dueTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold dueTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 288 (by decide); simp),
    (by apply siteBound g 292 (by decide); simp)⟩

theorem check_elicitingBitTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (elicitingBitTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold elicitingBitTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 328 (by decide); simp),
    (by apply siteBound g 332 (by decide); simp)⟩

theorem check_emptySpanTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (emptySpanTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold emptySpanTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 392 (by decide); simp)

theorem check_firstTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (firstTrace (buffers a)) (14) := by
  have g := e.geometry
  unfold firstTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 0 (by decide); simp),
    (by apply siteBound g 2 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (by simpa [slot] using frameScope g 0 8 (by decide) (by decide))),
    (by apply siteBound g 4 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 8 8 (by decide) (by decide))),
    (by apply siteBound g 6 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 16 8 (by decide) (by decide))),
    (by apply siteBound g 8 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 24 8 (by decide) (by decide))),
    (by apply siteBound g 10 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 32 8 (by decide) (by decide))),
    (by apply siteBound g 12 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 40 8 (by decide) (by decide))),
    (by apply siteBound g 14 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 48 8 (by decide) (by decide))),
    (by apply siteBound g 16 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 56 8 (by decide) (by decide))),
    (by apply siteBound g 18 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 64 8 (by decide) (by decide))),
    (by apply siteBound g 20 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 72 8 (by decide) (by decide))),
    (by apply siteBound g 22 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 80 8 (by decide) (by decide))),
    (by apply siteBound g 24 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 88 8 (by decide) (by decide))),
    (by apply siteBound g 26 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 96 8 (by decide) (by decide)))⟩

theorem check_flagShiftTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (flagShiftTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold flagShiftTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 310 (by decide); simp)

theorem check_flightBitTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (flightBitTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold flightBitTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 314 (by decide); simp),
    (by apply siteBound g 318 (by decide); simp)⟩

theorem check_floorTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (floorTrace (buffers a) a.input.x) (3) := by
  have g := e.geometry
  unfold floorTrace
  split
  · apply Fits.raise (m := 2) _ (by decide)
    refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 114 (by decide); simp),
      (by apply siteBound g 118 (by decide); simp)⟩
  · refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 114 (by decide); simp),
      (by apply siteBound g 118 (by decide); simp),
      (by apply siteBound g 122 (by decide); simp)⟩

theorem check_gapTestTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (gapTestTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold gapTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 268 (by decide); simp),
    (by apply siteBound g 272 (by decide); simp),
    (by apply siteBound g 274 (by decide); simp)⟩

theorem check_gateTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (gateTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold gateTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 38 (by decide); simp),
    (by apply siteBound g 40 (by decide); simp)⟩

theorem check_historyWordsTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) :
    Fits .linuxRV (buffers a) (historyWordsTrace (buffers a) (trailerPtr (buffers a) a.input.ring)) (3) := by
  have g := e.geometry
  unfold historyWordsTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 182 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.trailerFields valid ne).2.area g)),
    (by apply siteBound g 186 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.trailerFields valid ne).1.area g)),
    (by apply siteBound g 190 (by decide); simp)⟩

theorem check_infoTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    Fits .linuxRV (buffers a) (infoTrace (buffers a) (slotPtr (buffers a) item)) (1) := by
  have g := e.geometry
  unfold infoTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 228 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.slotField valid atSlot 16 (by decide) (by decide)).area g))

theorem check_initTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (initTrace (buffers a)) (5) := by
  have g := e.geometry
  unfold initTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 138 (by decide); simp),
    (by apply siteBound g 140 (by decide); simp),
    (by apply siteBound g 142 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 160 8 (by decide) (by decide))),
    (by apply siteBound g 144 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 168 8 (by decide) (by decide))),
    (by apply siteBound g 146 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 176 8 (by decide) (by decide)))⟩

theorem check_liveTestTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (liveTestTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold liveTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 232 (by decide); simp),
    (by apply siteBound g 236 (by decide); simp),
    (by apply siteBound g 240 (by decide); simp)⟩

end Quic.DetectLoss.Machine.RISCV64
