import Expected.QuicDetectLossX86Checked
import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SafeFields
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

theorem check_rowReadTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item)
    (tail : TailRows a.input.x (row :: rows)) :
    Fits os.profile (buffers a) (rowReadTrace (buffers a) (rowPtr (buffers a) a.input.ring a.input.x (row :: rows))) (1) := by
  have g := e.geometry
  unfold rowReadTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 499 4 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.rowField valid atSlot tail 8 (by decide) (by decide)).area g))

theorem check_rowStartTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (rowStartTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold rowStartTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 482 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 64 8 (by decide) (by decide))))),
    (by apply siteBound g 487 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 72 8 (by decide) (by decide))))),
    (by apply siteBound g 492 2 (by decide) (by decide); simp)⟩

theorem check_rowTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (rowTestTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold rowTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 494 3 (by decide) (by decide); simp),
    (by apply siteBound g 497 2 (by decide) (by decide); simp)⟩

theorem check_sameEndpointTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (sameEndpointTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold sameEndpointTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 557 3 (by decide) (by decide); simp),
    (by apply siteBound g 560 2 (by decide) (by decide); simp)⟩

theorem check_sampleCheckTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (sampleCheckTrace (buffers a) (connection a)) (2) := by
  have g := e.geometry
  unfold sampleCheckTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 473 7 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2288 (by decide) (by decide)).area g)),
    (by apply siteBound g 480 2 (by decide) (by decide); simp)⟩

theorem check_saturatedTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (saturatedTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold saturatedTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 135 7 (by decide) (by decide); simp),
    (by apply siteBound g 142 2 (by decide) (by decide); simp),
    (by apply siteBound g 171 7 (by decide) (by decide); simp)⟩

theorem check_saveEndpointsTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (saveEndpointsTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold saveEndpointsTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 565 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 80 8 (by decide) (by decide))),
    (by apply siteBound g 570 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 88 8 (by decide) (by decide)))⟩

theorem check_saveRowsTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (saveRowsTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold saveRowsTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 527 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 64 8 (by decide) (by decide))),
    (by apply siteBound g 532 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 72 8 (by decide) (by decide)))⟩

theorem check_saveTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (saveTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold saveTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 286 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 64 8 (by decide) (by decide)))

theorem check_scaleTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (scaleTrace (buffers a)) (4) := by
  have g := e.geometry
  unfold scaleTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 123 3 (by decide) (by decide); simp),
    (by apply siteBound g 126 4 (by decide) (by decide); simp),
    (by apply siteBound g 130 3 (by decide) (by decide); simp),
    (by apply siteBound g 133 2 (by decide) (by decide); simp)⟩

theorem check_scanTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (scanTestTrace (buffers a) (connection a)) (3) := by
  have g := e.geometry
  unfold scanTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 291 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 8 8 (by decide) (by decide))))),
    (by apply siteBound g 296 7 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2216 (by decide) (by decide)).area g)),
    (by apply siteBound g 303 6 (by decide) (by decide); simp)⟩

theorem check_sentinelTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (sentinelTestTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold sentinelTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 404 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (by simpa [slot] using frameScope g 0 8 (by decide) (by decide))))),
    (by apply siteBound g 409 2 (by decide) (by decide); simp)⟩

theorem check_sizeTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (sizeTrace (buffers a) (connection a)) (2) := by
  have g := e.geometry
  unfold sizeTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 236 8 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2216 (by decide) (by decide)).area g)),
    (by apply siteBound g 244 6 (by decide) (by decide); simp)⟩

theorem check_skipCCTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (skipCCTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold skipCCTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 636 6 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 24 8 (by decide) (by decide))))),
    (by apply siteBound g 642 2 (by decide) (by decide); simp)⟩

theorem check_skipPCTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (skipPCTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold skipPCTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 664 6 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 96 8 (by decide) (by decide))))),
    (by apply siteBound g 670 2 (by decide) (by decide); simp)⟩

theorem check_slotPtrTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (slotPtrTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold slotPtrTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 332 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 40 8 (by decide) (by decide))))),
    (by apply siteBound g 337 3 (by decide) (by decide); simp)⟩

theorem check_spaceSetup (e : Loaded l a) :
    Fits os.profile (buffers a) (spaceSetup (buffers a)) (4) := by
  have g := e.geometry
  unfold spaceSetup
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 37 3 (by decide) (by decide); simp),
    (by apply siteBound g 40 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 48 8 (by decide) (by decide))),
    (by apply siteBound g 45 5 (by decide) (by decide); simp),
    (by apply siteBound g 50 5 (by decide) (by decide); simp)⟩

theorem check_spaceTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (spaceTestTrace (buffers a)) (5) := by
  have g := e.geometry
  unfold spaceTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 358 3 (by decide) (by decide); simp),
    (by apply siteBound g 361 4 (by decide) (by decide); simp),
    (by apply siteBound g 365 6 (by decide) (by decide); simp),
    (by apply siteBound g 371 3 (by decide) (by decide); simp),
    (by apply siteBound g 374 2 (by decide) (by decide); simp)⟩

theorem check_spanDiffTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (spanDiffTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold spanDiffTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 575 3 (by decide) (by decide); simp)

theorem check_stageIndexTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (stageIndexTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold stageIndexTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 309 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 32 8 (by decide) (by decide)))

theorem check_successTraceHead (e : Loaded l a) :
    Fits os.profile (buffers a) ([⟨addr (buffers a).entry 685,2,[]⟩,⟨addr (buffers a).entry 687,2,[]⟩]) (2) := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 685 2 (by decide) (by decide); simp),
    (by apply siteBound g 687 2 (by decide) (by decide); simp)⟩

theorem check_trailerAtTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) :
    Fits os.profile (buffers a) (trailerAtTrace (buffers a) (trailerPtr (buffers a) a.input.ring)) (2) := by
  have g := e.geometry
  unfold trailerAtTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 271 4 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.trailerFields valid ne).2.area g)),
    (by apply siteBound g 275 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 72 8 (by decide) (by decide)))⟩

theorem check_updateLatestTrace (e : Loaded l a) (sent old : Address) :
    Fits os.profile (buffers a) (updateLatestTrace (buffers a) sent old) (3) := by
  have g := e.geometry
  unfold updateLatestTrace
  split
  · apply Fits.raise (m := 2) _ (by decide)
    refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 456 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 24 8 (by decide) (by decide))))),
      (by apply siteBound g 461 2 (by decide) (by decide); simp)⟩
  · refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 456 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 24 8 (by decide) (by decide))))),
      (by apply siteBound g 461 2 (by decide) (by decide); simp),
      (by apply siteBound g 463 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 24 8 (by decide) (by decide)))⟩

theorem check_useCurrentTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (useCurrentTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold useCurrentTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 562 3 (by decide) (by decide); simp)

theorem check_writeBestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (writeBestTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold writeBestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 585 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 96 8 (by decide) (by decide)))

theorem check_writeDeadlineTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (writeDeadlineTrace (buffers a) (spacePtr a)) (2) := by
  have g := e.geometry
  unfold writeDeadlineTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 437 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((space_field a 56 (by decide) (by decide)).area g)),
    (by apply siteBound g 442 5 (by decide) (by decide); simp)⟩

end Quic.DetectLoss.Machine.X86_64
