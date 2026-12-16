import Expected.QuicDetectLossX86Checked
import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SafeEntry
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

theorem check_locateTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (locateTrace (buffers a)) (4) := by
  have g := e.geometry
  unfold locateTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 14 3 (by decide) (by decide); simp),
    (by apply siteBound g 17 3 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inl (by simpa using requestScope g 0 8 (by decide) (by decide)))),
    (by apply siteBound g 20 3 (by decide) (by decide); simp),
    (by apply siteBound g 23 4 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inl (requestScope g 8 8 (by decide) (by decide))))⟩

theorem check_maximumTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (maximumTrace (buffers a) a.input.x) (3) := by
  have g := e.geometry
  unfold maximumTrace
  split
  · apply Fits.raise (m := 2) _ (by decide)
    refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 115 3 (by decide) (by decide); simp),
      (by apply siteBound g 118 2 (by decide) (by decide); simp)⟩
  · refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 115 3 (by decide) (by decide); simp),
      (by apply siteBound g 118 2 (by decide) (by decide); simp),
      (by apply siteBound g 120 3 (by decide) (by decide); simp)⟩

theorem check_measureTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (measureTrace (buffers a) (connection a)) (2) := by
  have g := e.geometry
  unfold measureTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 101 7 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2256 (by decide) (by decide)).area g)),
    (by apply siteBound g 108 7 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2272 (by decide) (by decide)).area g))⟩

theorem check_noBarrierTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (noBarrierTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold noBarrierTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 547 3 (by decide) (by decide); simp),
    (by apply siteBound g 550 2 (by decide) (by decide); simp)⟩

theorem check_numberTestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (numberTestTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold numberTestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 379 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 16 8 (by decide) (by decide))))),
    (by apply siteBound g 384 2 (by decide) (by decide); simp)⟩

theorem check_offsetTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (offsetTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold offsetTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 590 3 (by decide) (by decide); simp),
    (by apply siteBound g 593 3 (by decide) (by decide); simp),
    (by apply siteBound g 596 3 (by decide) (by decide); simp)⟩

theorem check_pcSetupHead (e : Loaded l a) :
    Fits os.profile (buffers a) ([⟨addr (buffers a).entry 672,3,[]⟩,⟨addr (buffers a).entry 675,5,[]⟩]) (2) := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 672 3 (by decide) (by decide); simp),
    (by apply siteBound g 675 5 (by decide) (by decide); simp)⟩

theorem check_readEarliestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (readEarliestTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold readEarliestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 537 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 80 8 (by decide) (by decide)))))

theorem check_readNumberTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    Fits os.profile (buffers a) (readNumberTrace (buffers a) (slotPtr (buffers a) item)) (1) := by
  have g := e.geometry
  unfold readNumberTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 376 3 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl (by simpa using ((a.input.slotField valid atSlot 0 (by decide) (by decide)).area g)))

theorem check_readPreviousTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (readPreviousTrace (buffers a)) (1) := by
  have g := e.geometry
  unfold readPreviousTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 552 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 88 8 (by decide) (by decide)))))

theorem check_readTimeTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    Fits os.profile (buffers a) (readTimeTrace (buffers a) (slotPtr (buffers a) item)) (1) := by
  have g := e.geometry
  unfold readTimeTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 386 4 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.slotField valid atSlot 8 (by decide) (by decide)).area g))

theorem check_readTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (readTrace (buffers a) (spacePtr a)) (2) := by
  have g := e.geometry
  unfold readTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 81 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((space_field a 16 (by decide) (by decide)).area g)),
    (by apply siteBound g 86 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 16 8 (by decide) (by decide)))⟩

theorem check_recordLaunchTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (recordLaunchTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold recordLaunchTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 314 3 (by decide) (by decide); simp),
    (by apply siteBound g 317 5 (by decide) (by decide); simp),
    (by apply siteBound g 322 5 (by decide) (by decide); simp)⟩

theorem check_rejectTraceHead (e : Loaded l a) :
    Fits os.profile (buffers a) ([⟨addr (buffers a).entry 689,5,[]⟩]) (1) := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 689 5 (by decide) (by decide); simp)

theorem check_requestTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (requestTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold requestTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 599 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 32 8 (by decide) (by decide))),
    (by apply siteBound g 604 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 40 8 (by decide) (by decide))),
    (by apply siteBound g 609 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (frameScope g 48 8 (by decide) (by decide)))⟩

theorem check_retireBack (e : Loaded l a) :
    Fits os.profile (buffers a) (retireBack (buffers a)) (1) := by
  have g := e.geometry
  unfold retireBack
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_singleton]
  exact (by apply siteBound g 631 5 (by decide) (by decide); simp)

theorem check_retireLaunchTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (retireLaunchTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold retireLaunchTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 618 3 (by decide) (by decide); simp),
    (by apply siteBound g 621 5 (by decide) (by decide); simp)⟩

theorem check_returnTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (returnTrace (buffers a)) (8) := by
  have g := e.geometry
  unfold returnTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 694 4 (by decide) (by decide); simp),
    (by apply siteBound g 698 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 120 8 (by decide) (by decide))))),
    (by apply siteBound g 700 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 128 8 (by decide) (by decide))))),
    (by apply siteBound g 702 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 136 8 (by decide) (by decide))))),
    (by apply siteBound g 704 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 144 8 (by decide) (by decide))))),
    (by apply siteBound g 706 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 152 8 (by decide) (by decide))))),
    (by apply siteBound g 707 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (g.stack_read (frameScope g 160 8 (by decide) (by decide))))),
    (by apply siteBound g 708 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (Or.inr (returnRoom g)))⟩

theorem check_ringWordsTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (ringWordsTrace (buffers a) (connection a)) (4) := by
  have g := e.geometry
  unfold ringWordsTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 250 7 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2200 (by decide) (by decide)).area g)),
    (by apply siteBound g 257 4 (by decide) (by decide); simp),
    (by apply siteBound g 261 7 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2192 (by decide) (by decide)).area g)),
    (by apply siteBound g 268 3 (by decide) (by decide); simp)⟩

theorem check_rowAckTrace (e : Loaded l a) (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item)
    (tail : TailRows a.input.x (row :: rows)) :
    Fits os.profile (buffers a) (rowAckTrace (buffers a) (rowPtr (buffers a) a.input.ring a.input.x (row :: rows)) row.acknowledged) (3) := by
  have g := e.geometry
  unfold rowAckTrace
  split
  · refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 508 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl (by have room := ((a.input.rowField valid atSlot tail 16 (by decide) (by decide)).area g);exact ⟨room.1,Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 8) _) room.2⟩)),
      (by apply siteBound g 513 2 (by decide) (by decide); simp),
      (by apply siteBound g 515 3 (by decide) (by decide); simp)⟩
  · apply Fits.raise (m := 2) _ (by decide)
    refine ⟨?_,Nat.le_refl _⟩
    simp only [List.cons_append,List.nil_append]
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 508 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl (by have room := ((a.input.rowField valid atSlot tail 16 (by decide) (by decide)).area g);exact ⟨room.1,Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 8) _) room.2⟩)),
      (by apply siteBound g 513 2 (by decide) (by decide); simp)⟩

theorem check_rowAdvanceTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (rowAdvanceTrace (buffers a)) (3) := by
  have g := e.geometry
  unfold rowAdvanceTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 518 4 (by decide) (by decide); simp),
    (by apply siteBound g 522 3 (by decide) (by decide); simp),
    (by apply siteBound g 525 2 (by decide) (by decide); simp)⟩

theorem check_rowCompareTrace (e : Loaded l a) :
    Fits os.profile (buffers a) (rowCompareTrace (buffers a)) (2) := by
  have g := e.geometry
  unfold rowCompareTrace
  refine ⟨?_,Nat.le_refl _⟩
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 503 3 (by decide) (by decide); simp),
    (by apply siteBound g 506 2 (by decide) (by decide); simp)⟩

end Quic.DetectLoss.Machine.X86_64
