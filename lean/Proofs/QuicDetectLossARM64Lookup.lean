import Proofs.QuicDetectLossLookup
import Expected.QuicRecordAtARM64Baseline
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RecordLaunch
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

variable {i : Nat} {item : Expected.Slot}

def recordSetup (p : Buffers) (c : Address) :=
  scanTestTrace p c ++ (stageIndexTrace p ++ (recordLaunchTrace p ++ [callEvent p .record]))

theorem record_start (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (more : i < a.input.x.occupied.length) (h : Scanning a s i 220) :
    ∃ t, Steps (buffers a).entry (recordSetup (buffers a) (connection a)) s t ∧ RecordStart a t i := by
  obtain ⟨u,test,next⟩ := scanTest_run e valid h
  rw [if_neg (Nat.not_le_of_lt more)] at next
  obtain ⟨v,store,ready,word⟩ := stageIndex_run e next
  obtain ⟨t,launch,enter⟩ := recordLaunch_run e more ready word
  exact ⟨t,test.append (store.append launch),enter⟩

theorem scan_done (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (h : Scanning a s a.input.x.occupied.length 220) :
    ∃ t, Steps (buffers a).entry (scanTestTrace (buffers a) (connection a)) s t ∧
      Scanning a t a.input.x.occupied.length 540 := by
  obtain ⟨t,test,next⟩ := scanTest_run e valid h
  rw [if_pos (Nat.le_refl _)] at next
  exact ⟨t,test,next⟩

theorem RecordStart.lookup (h : RecordStart a s i) (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (atSlot : a.input.x.occupied[i]? = some item) : Lookup (RecordAt.ARM64.inputWords s) item := by
  have same : View (buffers a) (arena a s) (arena a s) := fun _ _ => rfl
  have actual := (Progress.stable (a := a.input) h.progress valid).lookup valid atSlot
  have f2192 : Field (buffers a) (connection a+2192) (a.input.c+2192) :=
    a.input.connField 2192 (by decide) (by decide)
  have f2200 : Field (buffers a) (connection a+2200) (a.input.c+2200) :=
    a.input.connField 2200 (by decide) (by decide)
  have f2208 : Field (buffers a) (connection a+2208) (a.input.c+2208) :=
    a.input.connField 2208 (by decide) (by decide)
  have word : s.mem.read64 (workWord (buffers a) 0) = BitVec.ofNat 64 i := h.word
  change Lookup ⟨s.mem.read64 (reg s 0+2192),s.mem.read64 (reg s 0+2200),
    s.mem.read64 (reg s 0+2208),s.mem.read64 (reg s 1)⟩ item
  rw [h.conn,h.arg,word,
    prior_word same e f2192,prior_word same e f2200,prior_word same e f2208]
  exact actual

end Quic.DetectLoss.Machine.ARM64
