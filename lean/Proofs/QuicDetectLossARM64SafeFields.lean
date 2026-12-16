import Expected.QuicDetectLossARM64Checked
import Proofs.QuicPersistentCongestionARM64Equal
import Expected.QuicDetectLossARM64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64SafeEntry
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

theorem check_locateTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (locateTrace (buffers a)) (4) := by
  have g := e.geometry
  unfold locateTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 28 (by decide); simp),
    (by apply siteBound g 32 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inl (by simpa using requestScope g 0 8 (by decide) (by decide)))),
    (by apply siteBound g 36 (by decide); simp),
    (by apply siteBound g 40 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inl (requestScope g 8 8 (by decide) (by decide))))⟩

theorem check_maximumTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (maximumTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold maximumTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 112 (by decide); simp),
    (by apply siteBound g 116 (by decide); simp)⟩

theorem check_measureTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (measureTrace (buffers a) (connection a)) (2) := by
  have g := e.geometry
  unfold measureTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 104 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2256 (by decide) (by decide)).area g)),
    (by apply siteBound g 108 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2272 (by decide) (by decide)).area g))⟩

theorem check_noBarrierTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (noBarrierTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold noBarrierTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 464 (by decide); simp)

theorem check_numberTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (numberTestTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold numberTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 296 (by decide); simp),
    (by apply siteBound g 300 (by decide); simp)⟩

theorem check_offsetTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (offsetTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold offsetTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 508 (by decide); simp),
    (by apply siteBound g 512 (by decide); simp)⟩

theorem check_pcSetupHead (e : Loaded l a) :
    Fits os.profile (buffers a) ([⟨(buffers a).entry+572,4,[]⟩,⟨(buffers a).entry+576,4,[]⟩]) (2) := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 572 (by decide); simp),
    (by apply siteBound g 576 (by decide); simp)⟩

theorem check_readEarliestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (readEarliestTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold readEarliestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 456 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 144 8 (by decide) (by decide)))))

theorem check_readNumberTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    Fits os.profile (buffers a) (readNumberTrace (buffers a) (slotPtr (buffers a) item)) (1) := by
  have g := e.geometry
  unfold readNumberTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 292 (by decide); rw [List.forall_mem_singleton]; exact Or.inl (by simpa using ((a.input.slotField valid atSlot 0 (by decide) (by decide)).area g)))

theorem check_readPreviousTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (readPreviousTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold readPreviousTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 468 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 152 8 (by decide) (by decide)))))

theorem check_readTimeTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    Fits os.profile (buffers a) (readTimeTrace (buffers a) (slotPtr (buffers a) item)) (1) := by
  have g := e.geometry
  unfold readTimeTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 304 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.slotField valid atSlot 8 (by decide) (by decide)).area g))

theorem check_readTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (readTrace (buffers a) (spacePtr a)) (1) := by
  have g := e.geometry
  unfold readTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 92 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((space_field a 16 (by decide) (by decide)).area g))

theorem check_recordLaunchTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (recordLaunchTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold recordLaunchTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 240 (by decide); simp),
    (by apply siteBound g 244 (by decide); simp),
    (by apply siteBound g 248 (by decide); simp)⟩

theorem check_rejectTraceHead (e : Loaded l a) :
    Fits os.profile (buffers a) ([⟨(buffers a).entry+592,4,[]⟩]) (1) := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 592 (by decide); simp)

theorem check_requestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (requestTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold requestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 516 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 96 16 (by decide) (by decide))),
    (by apply siteBound g 520 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 112 8 (by decide) (by decide)))⟩

theorem check_retireBack (e : Loaded l a) :
    Fits os.profile (buffers a) (retireBack (buffers a)) (1) := by
  have g := e.geometry
  unfold retireBack
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 536 (by decide); simp)

theorem check_retireLaunchTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (retireLaunchTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold retireLaunchTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 524 (by decide); simp),
    (by apply siteBound g 528 (by decide); simp)⟩

theorem check_returnTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (returnTrace (buffers a)) (7) := by
  have g := e.geometry
  unfold returnTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 596 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 80 16 (by decide) (by decide))))),
    (by apply siteBound g 600 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 64 16 (by decide) (by decide))))),
    (by apply siteBound g 604 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 48 16 (by decide) (by decide))))),
    (by apply siteBound g 608 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 32 16 (by decide) (by decide))))),
    (by apply siteBound g 612 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 16 16 (by decide) (by decide))))),
    (by apply siteBound g 616 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (by simpa [slot] using frameScope g 0 16 (by decide) (by decide))))),
    (by apply siteBound g 620 (by decide); simp)⟩

theorem check_ringWordsTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (ringWordsTrace (buffers a) (connection a)) (2) := by
  have g := e.geometry
  unfold ringWordsTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 188 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2200 (by decide) (by decide)).area g)),
    (by apply siteBound g 192 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2192 (by decide) (by decide)).area g))⟩

theorem check_rowAckTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item)
    (tail : TailRows a.input.x (row :: rows)) :
    Fits os.profile (buffers a) (rowAckTrace (buffers a) (rowPtr (buffers a) a.input.ring a.input.x (row :: rows))) (3) := by
  have g := e.geometry
  unfold rowAckTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 428 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.rowField valid atSlot tail 16 (by decide) (by decide)).area g)),
    (by apply siteBound g 432 (by decide); simp),
    (by apply siteBound g 436 (by decide); simp)⟩

theorem check_rowAdvanceTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (rowAdvanceTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold rowAdvanceTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 440 (by decide); simp),
    (by apply siteBound g 444 (by decide); simp),
    (by apply siteBound g 448 (by decide); simp)⟩

theorem check_rowCompareTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (rowCompareTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold rowCompareTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 420 (by decide); simp),
    (by apply siteBound g 424 (by decide); simp)⟩

end Quic.DetectLoss.Machine.ARM64
