import Expected.QuicDetectLossRISCV64Checked
import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SafeEntry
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

theorem check_locateTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (locateTrace (buffers a)) (4) := by
  have g := e.geometry
  unfold locateTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 28 (by decide); simp),
    (by apply siteBound g 30 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inl (by simpa using requestScope g 0 8 (by decide) (by decide)))),
    (by apply siteBound g 32 (by decide); simp),
    (by apply siteBound g 34 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inl (requestScope g 8 8 (by decide) (by decide))))⟩

theorem check_maximumTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (maximumTrace (buffers a) a.input.x) (2) := by
  have g := e.geometry
  unfold maximumTrace
  split
  · apply Fits.raise (m := 1) _ (by decide)
    refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_singleton]
    exact (by apply siteBound g 94 (by decide); simp)
  · refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 94 (by decide); simp),
      (by apply siteBound g 98 (by decide); simp)⟩

theorem check_measureTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (measureTrace (buffers a) (connection a)) (4) := by
  have g := e.geometry
  unfold measureTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 78 (by decide); simp),
    (by apply siteBound g 82 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2256 (by decide) (by decide)).area g)),
    (by apply siteBound g 86 (by decide); simp),
    (by apply siteBound g 90 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2272 (by decide) (by decide)).area g))⟩

theorem check_noBarrierTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (noBarrierTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold noBarrierTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 396 (by decide); simp)

theorem check_numberTestTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (numberTestTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold numberTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 260 (by decide); simp)

theorem check_offsetTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (offsetTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold offsetTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 424 (by decide); simp),
    (by apply siteBound g 428 (by decide); simp)⟩

theorem check_pcSetupHead (e : Loaded l a) :
    Fits .linuxRV (buffers a) ([event (buffers a) 472,event (buffers a) 474]) (2) := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 472 (by decide); simp),
    (by apply siteBound g 474 (by decide); simp)⟩

theorem check_readEarliestTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (readEarliestTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold readEarliestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 390 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 160 8 (by decide) (by decide)))))

theorem check_readNumberTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    Fits .linuxRV (buffers a) (readNumberTrace (buffers a) (slotPtr (buffers a) item)) (1) := by
  have g := e.geometry
  unfold readNumberTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 256 (by decide); rw [List.forall_mem_singleton]; exact Or.inl (by simpa using ((a.input.slotField valid atSlot 0 (by decide) (by decide)).area g)))

theorem check_readPreviousTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (readPreviousTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold readPreviousTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 400 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 168 8 (by decide) (by decide)))))

theorem check_readTimeTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    Fits .linuxRV (buffers a) (readTimeTrace (buffers a) (slotPtr (buffers a) item)) (1) := by
  have g := e.geometry
  unfold readTimeTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 264 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.slotField valid atSlot 8 (by decide) (by decide)).area g))

theorem check_readTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (readTrace (buffers a) (spacePtr a)) (1) := by
  have g := e.geometry
  unfold readTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 68 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((space_field a 16 (by decide) (by decide)).area g))

theorem check_recordLaunchTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (recordLaunchTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold recordLaunchTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 212 (by decide); simp),
    (by apply siteBound g 214 (by decide); simp),
    (by apply siteBound g 216 (by decide); simp)⟩

theorem check_rejectTraceHead (e : Loaded l a) :
    Fits .linuxRV (buffers a) ([event (buffers a) 484]) (1) := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 484 (by decide); simp)

theorem check_requestTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (requestTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold requestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 432 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 112 8 (by decide) (by decide))),
    (by apply siteBound g 434 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 120 8 (by decide) (by decide))),
    (by apply siteBound g 436 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 128 8 (by decide) (by decide)))⟩

theorem check_retireBack (e : Loaded l a) :
    Fits .linuxRV (buffers a) (retireBack (buffers a)) (1) := by
  have g := e.geometry
  unfold retireBack
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 446 (by decide); simp)

theorem check_retireLaunchTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (retireLaunchTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold retireLaunchTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 438 (by decide); simp),
    (by apply siteBound g 440 (by decide); simp)⟩

theorem check_returnTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (returnTrace (buffers a)) (15) := by
  have g := e.geometry
  unfold returnTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 486 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (by simpa [slot] using frameScope g 0 8 (by decide) (by decide))))),
    (by apply siteBound g 488 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 8 8 (by decide) (by decide))))),
    (by apply siteBound g 490 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 16 8 (by decide) (by decide))))),
    (by apply siteBound g 492 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 24 8 (by decide) (by decide))))),
    (by apply siteBound g 494 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 32 8 (by decide) (by decide))))),
    (by apply siteBound g 496 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 40 8 (by decide) (by decide))))),
    (by apply siteBound g 498 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 48 8 (by decide) (by decide))))),
    (by apply siteBound g 500 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 56 8 (by decide) (by decide))))),
    (by apply siteBound g 502 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 64 8 (by decide) (by decide))))),
    (by apply siteBound g 504 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 72 8 (by decide) (by decide))))),
    (by apply siteBound g 506 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 80 8 (by decide) (by decide))))),
    (by apply siteBound g 508 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 88 8 (by decide) (by decide))))),
    (by apply siteBound g 510 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 96 8 (by decide) (by decide))))),
    (by apply siteBound g 512 (by decide); simp),
    finalFetch g (by rw [buffer_entry e]; exact e.codeAligned)⟩

theorem check_ringWordsTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (ringWordsTrace (buffers a) (connection a)) (4) := by
  have g := e.geometry
  unfold ringWordsTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 160 (by decide); simp),
    (by apply siteBound g 164 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2200 (by decide) (by decide)).area g)),
    (by apply siteBound g 168 (by decide); simp),
    (by apply siteBound g 172 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2192 (by decide) (by decide)).area g))⟩

theorem check_rowAckTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item)
    (tail : TailRows a.input.x (row :: rows)) :
    Fits .linuxRV (buffers a) (rowAckTrace (buffers a) (rowPtr (buffers a) a.input.ring a.input.x (row :: rows)) row.acknowledged) (4) := by
  have g := e.geometry
  unfold rowAckTrace
  split
  · refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 366 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.rowField valid atSlot tail 16 (by decide) (by decide)).area g)),
      (by apply siteBound g 370 (by decide); simp),
      (by apply siteBound g 374 (by decide); simp),
      (by apply siteBound g 378 (by decide); simp)⟩
  · apply Fits.raise (m := 3) _ (by decide)
    refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 366 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.rowField valid atSlot tail 16 (by decide) (by decide)).area g)),
      (by apply siteBound g 370 (by decide); simp),
      (by apply siteBound g 374 (by decide); simp)⟩

theorem check_rowAdvanceTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (rowAdvanceTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold rowAdvanceTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 380 (by decide); simp),
    (by apply siteBound g 382 (by decide); simp),
    (by apply siteBound g 384 (by decide); simp)⟩

theorem check_rowCompareTrace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (rowCompareTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold rowCompareTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 362 (by decide); simp)

end Quic.DetectLoss.Machine.RISCV64
