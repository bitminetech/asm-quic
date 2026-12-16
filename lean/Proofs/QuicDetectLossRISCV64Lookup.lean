import Proofs.QuicDetectLossLookup
import Expected.QuicRecordAtRVBaseline
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RecordLaunch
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

variable {i : Nat} {item : Expected.Slot}

def recordSetup (p : Buffers) (c : Address) :=
  scanTestTrace p c ++ (stageIndexTrace p ++ (recordLaunchTrace p ++ [callEvent p .record]))

theorem record_start (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (more : i < a.input.x.occupied.length) (h : Scanning a s i 196) :
    ∃ t, Steps (buffers a).entry (recordSetup (buffers a) (connection a)) s t ∧ RecordStart a t i := by
  obtain ⟨u,test,next⟩ := scanTest_run e valid h
  rw [if_neg (Nat.not_le_of_lt more)] at next
  obtain ⟨v,store,ready,word⟩ := stageIndex_run e next
  obtain ⟨t,launch,enter⟩ := recordLaunch_run e more ready word
  exact ⟨t,test.append (store.append launch),enter⟩

theorem scan_done (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (h : Scanning a s a.input.x.occupied.length 196) :
    ∃ t, Steps (buffers a).entry (scanTestTrace (buffers a) (connection a)) s t ∧
      Scanning a t a.input.x.occupied.length 448 := by
  obtain ⟨t,test,next⟩ := scanTest_run e valid h
  rw [if_pos (Nat.le_refl _)] at next
  exact ⟨t,test,next⟩

def recordWords (a : Invocation) (s : RAMMachine) : RecordAt.Registered.Input :=
  ⟨mappedBytes (mapping a s) (connection a+2192) 8,mappedBytes (mapping a s) (connection a+2200) 8,
    mappedBytes (mapping a s) (connection a+2208) 8,mappedBytes (mapping a s) (workWord (buffers a) 0) 8⟩

theorem RecordStart.lookup (h : RecordStart a s i) (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (atSlot : a.input.x.occupied[i]? = some item) : Lookup (recordWords a s) item := by
  have same : View (buffers a) (arena a s) (arena a s) := fun _ _ => rfl
  have actual := (Progress.stable (a := a.input) h.progress valid).lookup valid atSlot
  have f2192 : Field (buffers a) (connection a+2192) (a.input.c+2192) :=
    a.input.connField 2192 (by decide) (by decide)
  have f2200 : Field (buffers a) (connection a+2200) (a.input.c+2200) :=
    a.input.connField 2200 (by decide) (by decide)
  have f2208 : Field (buffers a) (connection a+2208) (a.input.c+2208) :=
    a.input.connField 2208 (by decide) (by decide)
  have word : mappedBytes (mapping a s) (workWord (buffers a) 0) 8 = BitVec.ofNat 64 i :=
    (mappedWord (v := slot (buffers a) 112) (stackFit e.geometry (d := 112) (by decide)).2.2
      (show bytes a s = bytes a s from rfl)).trans h.word
  unfold recordWords
  rw [word,
    prior_word same e f2192,prior_word same e f2200,prior_word same e f2208]
  exact actual

end Quic.DetectLoss.Machine.RISCV64
