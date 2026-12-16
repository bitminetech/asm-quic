import Expected.QuicDetectLossRISCV64Checked
import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SafeFields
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

theorem check_rowReadTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item)
    (tail : TailRows a.input.x (row :: rows)) :
    Fits .linuxRV (buffers a) (rowReadTrace (buffers a) (rowPtr (buffers a) a.input.ring a.input.x (row :: rows))) (1) := by
  have g := e.geometry
  unfold rowReadTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 358 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.rowField valid atSlot tail 8 (by decide) (by decide)).area g))

theorem check_rowStartTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (rowStartTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold rowStartTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 348 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 144 8 (by decide) (by decide))))),
    (by apply siteBound g 350 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 152 8 (by decide) (by decide))))),
    (by apply siteBound g 352 (by decide); simp)⟩

theorem check_rowTestTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (rowTestTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold rowTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 354 (by decide); simp)

theorem check_sameEndpointTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (sameEndpointTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold sameEndpointTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 402 (by decide); simp)

theorem check_sampleCheckTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (sampleCheckTrace (buffers a) (connection a)) (3) := by
  have g := e.geometry
  unfold sampleCheckTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 336 (by decide); simp),
    (by apply siteBound g 340 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2288 (by decide) (by decide)).area g)),
    (by apply siteBound g 344 (by decide); simp)⟩

theorem check_saturatedTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (saturatedTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold saturatedTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 110 (by decide); simp),
    (by apply siteBound g 112 (by decide); simp),
    (by apply siteBound g 136 (by decide); simp)⟩

theorem check_saveEndpointsTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (saveEndpointsTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold saveEndpointsTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 408 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 160 8 (by decide) (by decide))),
    (by apply siteBound g 410 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 168 8 (by decide) (by decide)))⟩

theorem check_saveRowsTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (saveRowsTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold saveRowsTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 386 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 144 8 (by decide) (by decide))),
    (by apply siteBound g 388 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 152 8 (by decide) (by decide)))⟩

theorem check_saveTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (saveTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold saveTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 192 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 144 8 (by decide) (by decide))),
    (by apply siteBound g 194 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 152 8 (by decide) (by decide)))⟩

theorem check_scaleTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (scaleTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold scaleTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 100 (by decide); simp),
    (by apply siteBound g 104 (by decide); simp),
    (by apply siteBound g 106 (by decide); simp)⟩

theorem check_scanTestTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (scanTestTrace (buffers a) (connection a)) (3) := by
  have g := e.geometry
  unfold scanTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 196 (by decide); simp),
    (by apply siteBound g 200 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2216 (by decide) (by decide)).area g)),
    (by apply siteBound g 204 (by decide); simp)⟩

theorem check_sentinelTestTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (sentinelTestTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold sentinelTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 278 (by decide); simp),
    (by apply siteBound g 280 (by decide); simp)⟩

theorem check_sizeTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (sizeTrace (buffers a) (connection a)) (3) := by
  have g := e.geometry
  unfold sizeTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 148 (by decide); simp),
    (by apply siteBound g 152 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2216 (by decide) (by decide)).area g)),
    (by apply siteBound g 156 (by decide); simp)⟩

theorem check_skipCCTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (skipCCTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold skipCCTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 448 (by decide); simp)

theorem check_skipPCTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (skipPCTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold skipPCTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 466 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 176 8 (by decide) (by decide))))),
    (by apply siteBound g 468 (by decide); simp)⟩

theorem check_slotPtrTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (slotPtrTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold slotPtrTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 222 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 120 8 (by decide) (by decide))))),
    (by apply siteBound g 224 (by decide); simp)⟩

theorem check_spaceSetup (e : Loaded l a) :
    Fits .linuxRV (buffers a) (spaceSetup (buffers a)) (4) := by
  have g := e.geometry
  unfold spaceSetup
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 44 (by decide); simp),
    (by apply siteBound g 46 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 128 8 (by decide) (by decide))),
    (by apply siteBound g 48 (by decide); simp),
    (by apply siteBound g 50 (by decide); simp)⟩

theorem check_spaceTestTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (spaceTestTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold spaceTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 244 (by decide); simp),
    (by apply siteBound g 248 (by decide); simp),
    (by apply siteBound g 252 (by decide); simp)⟩

theorem check_spanDiffTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (spanDiffTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold spanDiffTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 412 (by decide); simp)

theorem check_stageIndexTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (stageIndexTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold stageIndexTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 208 (by decide); simp),
    (by apply siteBound g 210 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 112 8 (by decide) (by decide)))⟩

theorem check_successTraceHead (e : Loaded l a) :
    Fits .linuxRV (buffers a) ([event (buffers a) 480,event (buffers a) 482]) (2) := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 480 (by decide); simp),
    (by apply siteBound g 482 (by decide); simp)⟩

theorem check_trailerAtTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (trailerAtTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold trailerAtTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 176 (by decide); simp),
    (by apply siteBound g 178 (by decide); simp),
    (by apply siteBound g 180 (by decide); simp)⟩

theorem check_updateLatestTrace (e : Loaded l a) (sent old : Address) :
    Fits .linuxRV (buffers a) (updateLatestTrace (buffers a) sent old) (2) := by
  have g := e.geometry
  unfold updateLatestTrace
  split
  · apply Fits.raise (m := 1) _ (by decide)
    refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_singleton]
    exact (by apply siteBound g 322 (by decide); simp)
  · refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 322 (by decide); simp),
      (by apply siteBound g 326 (by decide); simp)⟩

theorem check_useCurrentTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (useCurrentTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold useCurrentTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 406 (by decide); simp)

theorem check_writeBestTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (writeBestTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold writeBestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 422 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 176 8 (by decide) (by decide)))

theorem check_writeDeadlineTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (writeDeadlineTrace (buffers a) (spacePtr a)) (2) := by
  have g := e.geometry
  unfold writeDeadlineTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 304 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((space_field a 56 (by decide) (by decide)).area g)),
    (by apply siteBound g 308 (by decide); simp)⟩

end Quic.DetectLoss.Machine.RISCV64
