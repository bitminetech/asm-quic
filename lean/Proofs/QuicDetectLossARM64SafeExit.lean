import Expected.QuicDetectLossARM64Checked
import Proofs.QuicPersistentCongestionARM64Equal
import Expected.QuicDetectLossARM64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64SafeFields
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

theorem check_rowReadTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item)
    (tail : TailRows a.input.x (row :: rows)) :
    Fits os.profile (buffers a) (rowReadTrace (buffers a) (rowPtr (buffers a) a.input.ring a.input.x (row :: rows))) (1) := by
  have g := e.geometry
  unfold rowReadTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 416 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.rowField valid atSlot tail 8 (by decide) (by decide)).area g))

theorem check_rowStartTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (rowStartTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold rowStartTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 404 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 128 16 (by decide) (by decide))))),
    (by apply siteBound g 408 (by decide); simp)⟩

theorem check_rowTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (rowTestTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold rowTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 412 (by decide); simp)

theorem check_sameEndpointTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (sameEndpointTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold sameEndpointTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 472 (by decide); simp),
    (by apply siteBound g 476 (by decide); simp)⟩

theorem check_sampleCheckTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (sampleCheckTrace (buffers a) (connection a)) (3) := by
  have g := e.geometry
  unfold sampleCheckTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 392 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2288 (by decide) (by decide)).area g)),
    (by apply siteBound g 396 (by decide); simp),
    (by apply siteBound g 400 (by decide); simp)⟩

theorem check_saturatedTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (saturatedTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold saturatedTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 128 (by decide); simp),
    (by apply siteBound g 132 (by decide); simp),
    (by apply siteBound g 160 (by decide); simp)⟩

theorem check_saveEndpointsTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (saveEndpointsTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold saveEndpointsTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 484 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 144 16 (by decide) (by decide)))

theorem check_saveRowsTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (saveRowsTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold saveRowsTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 452 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 128 16 (by decide) (by decide)))

theorem check_saveTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (saveTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold saveTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 216 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 128 16 (by decide) (by decide)))

theorem check_scaleTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (scaleTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold scaleTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 120 (by decide); simp),
    (by apply siteBound g 124 (by decide); simp)⟩

theorem check_scanTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (scanTestTrace (buffers a) (connection a)) (3) := by
  have g := e.geometry
  unfold scanTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 220 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2216 (by decide) (by decide)).area g)),
    (by apply siteBound g 224 (by decide); simp),
    (by apply siteBound g 228 (by decide); simp)⟩

theorem check_sentinelTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (sentinelTestTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold sentinelTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 320 (by decide); simp),
    (by apply siteBound g 324 (by decide); simp)⟩

theorem check_sizeTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (sizeTrace (buffers a) (connection a)) (2) := by
  have g := e.geometry
  unfold sizeTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 180 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2216 (by decide) (by decide)).area g)),
    (by apply siteBound g 184 (by decide); simp)⟩

theorem check_skipCCTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (skipCCTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold skipCCTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 540 (by decide); simp)

theorem check_skipPCTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (skipPCTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold skipPCTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 564 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 160 8 (by decide) (by decide))))),
    (by apply siteBound g 568 (by decide); simp)⟩

theorem check_slotPtrTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (slotPtrTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold slotPtrTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 256 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 104 8 (by decide) (by decide))))),
    (by apply siteBound g 260 (by decide); simp)⟩

theorem check_spaceSetup (e : Loaded l a) :
    Fits os.profile (buffers a) (spaceSetup (buffers a)) (4) := by
  have g := e.geometry
  unfold spaceSetup
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 52 (by decide); simp),
    (by apply siteBound g 56 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 112 8 (by decide) (by decide))),
    (by apply siteBound g 60 (by decide); simp),
    (by apply siteBound g 64 (by decide); simp)⟩

theorem check_spaceTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (spaceTestTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold spaceTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 280 (by decide); simp),
    (by apply siteBound g 284 (by decide); simp),
    (by apply siteBound g 288 (by decide); simp)⟩

theorem check_spanDiffTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (spanDiffTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold spanDiffTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 488 (by decide); simp)

theorem check_stageIndexTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (stageIndexTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold stageIndexTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 232 (by decide); simp),
    (by apply siteBound g 236 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 96 8 (by decide) (by decide)))⟩

theorem check_successTraceHead (e : Loaded l a) :
    Fits os.profile (buffers a) ([⟨(buffers a).entry+584,4,[]⟩,⟨(buffers a).entry+588,4,[]⟩]) (2) := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 584 (by decide); simp),
    (by apply siteBound g 588 (by decide); simp)⟩

theorem check_trailerAtTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (trailerAtTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold trailerAtTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 196 (by decide); simp),
    (by apply siteBound g 200 (by decide); simp)⟩

theorem check_updateLatestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (updateLatestTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold updateLatestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 376 (by decide); simp),
    (by apply siteBound g 380 (by decide); simp)⟩

theorem check_useCurrentTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (useCurrentTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold useCurrentTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 480 (by decide); simp)

theorem check_writeBestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (writeBestTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold writeBestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 504 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 160 8 (by decide) (by decide)))

theorem check_writeDeadlineTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (writeDeadlineTrace (buffers a) (spacePtr a)) (2) := by
  have g := e.geometry
  unfold writeDeadlineTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 356 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((space_field a 56 (by decide) (by decide)).area g)),
    (by apply siteBound g 360 (by decide); simp)⟩

end Quic.DetectLoss.Machine.ARM64
