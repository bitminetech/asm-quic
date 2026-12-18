import Proofs.QuicFrameCloseARM64Inputs

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem tempBase (h : DrainReady a s) :
    Quic.CloseTimer.ARM64.stackBase s = a.b.stackBase os.profile :=
  (congrArg (· - 48) (drainStack h)).trans (childBase _ _)

theorem tempZero (e : Loaded load a) (h : DrainReady a s) :
    privateWord os.profile a.b (Quic.CloseTimer.ARM64.stackBase s) := by
  rw [tempBase h]
  simpa using privateCell e.geometry 0 (by decide) (by decide)

theorem tempStores (e : Loaded load a) (h : DrainReady a s) :
    allWords (privateWord os.profile a.b) (Quic.ConnDrain.ARM64.timerScratch s) := by
  intro x hx
  simp only [Quic.ConnDrain.ARM64.timerScratch,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact tempZero e h
  · simp only [tempBase h]
    exact privateCell e.geometry 8 (by decide) (by decide)
  · simp only [tempBase h]
    exact privateCell e.geometry 16 (by decide) (by decide)
  · simp only [tempBase h]
    exact privateCell e.geometry 24 (by decide) (by decide)
  · simp only [tempBase h]
    exact privateCell e.geometry 32 (by decide) (by decide)

theorem resultStores (e : Loaded load a) (h : DrainReady a s) :
    allWords (privateWord os.profile a.b) (Quic.ConnDrain.ARM64.scratchResult s) := by
  intro x hx
  simp only [Quic.ConnDrain.ARM64.scratchResult,List.mem_map,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  obtain ⟨_,_,rfl⟩ := hx
  simp only [tempBase h]
  exact privateCell e.geometry 40 (by decide) (by decide)

theorem memoryPlan (e : Loaded load a) (h : DrainReady a s) {code : Address} (i : DrainInputs os.profile a.b (original a) code s.mem.read64) :
    ∃ xs, Quic.ConnDrain.ARM64.expectedMemory s = Quic.ConnDrain.ARM64.applyStores s.mem xs ∧
      StorePlan os.profile a.b xs (drainWrites a.b (original a) code) := by
  let k := if Quic.ConnDrain.ARM64.lifecycle s = 3 then 2 else 3
  have active : allWords (stateWord a.b) (drainWrites a.b (original a) code) :=
    drainChanges e.geometry _
  by_cases high : 4 ≤ (Quic.ConnDrain.ARM64.lifecycle s).toNat
  · rw [inactive (lifeAtEntry h i) high code]
    refine ⟨[],?_,publicStores _ (by intro _ hx;cases hx)⟩
    unfold Quic.ConnDrain.ARM64.expectedMemory
    rw [if_pos high]
    rfl
  · refine ⟨_,?_,interleavePlan e.geometry active (tempStores e h) (resultStores e h) k⟩
    unfold Quic.ConnDrain.ARM64.expectedMemory
    rw [if_neg high]
    have state : Quic.PTOPeriodUncapped.ARM64.ptr s 0 = a.b.state := h.conn
    have clock : Quic.PTOPeriodUncapped.ARM64.ptr s 1 = a.b.now := h.time
    have error : Quic.PTOPeriodUncapped.ARM64.ptr s 2 = a.b.peer os.profile := h.errorPtr
    simp only [state,clock,error,i.result]
    rfl

end Quic.FrameClose.ARM64
