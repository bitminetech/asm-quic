import Proofs.QuicFrameCloseRISCV64Inputs

noncomputable section
namespace Quic.FrameClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem tempSlot (e : Loaded load a) (s : RAMMachine) (i : Nat) (hi : i < 6) :
    privateWord .linuxRV a.b (Quic.CloseTimer.RISCV64.slot (drainState a s).call.timer i) := by
  change privateWord .linuxRV a.b (a.b.childSP .linuxRV - 48 + BitVec.ofNat 64 (8 * i))
  rw [childBase]
  exact privateCell e.geometry _ (by omega) (by omega)

theorem tempStores (e : Loaded load a) (s : RAMMachine) :
    allWords (privateWord .linuxRV a.b) (Quic.ConnDrain.RISCV64.scratch (drainState a s).call) := by
  intro x hx
  simp only [Quic.ConnDrain.RISCV64.scratch,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact tempSlot e s 0 (by decide)
  · exact tempSlot e s 1 (by decide)
  · exact tempSlot e s 2 (by decide)
  · exact tempSlot e s 3 (by decide)

theorem resultStores (e : Loaded load a) (s : RAMMachine) :
    allWords (privateWord .linuxRV a.b) (Quic.ConnDrain.RISCV64.scratchResult (drainState a s).placement (drainState a s).call) := by
  intro x hx
  simp only [Quic.ConnDrain.RISCV64.scratchResult,List.mem_map,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  obtain ⟨_,_,rfl⟩ := hx
  exact tempSlot e s 4 (by decide)

theorem memoryPlan (e : Loaded load a) (h : DrainReady a s) {code : Address} (i : DrainInputs .linuxRV a.b (original a) code (fun v => mappedBytes (Quic.CloseTimer.RISCV64.view (drainState a s).placement s) v 8)) :
    ∃ xs, Quic.ConnDrain.RISCV64.expectedMemory (drainState a s).placement (drainState a s).call = memoryStores a s xs ∧
      StorePlan .linuxRV a.b xs (drainWrites a.b (original a) code) := by
  let k := if Quic.ConnDrain.RISCV64.lifecycle (drainState a s).placement (drainState a s).call = 3 then 2 else 3
  have active : allWords (stateWord a.b) (drainWrites a.b (original a) code) :=
    drainChanges e.geometry _
  by_cases high : 4 ≤ (Quic.ConnDrain.RISCV64.lifecycle (drainState a s).placement (drainState a s).call).toNat
  · rw [inactive (lifeAtEntry h i) high code]
    refine ⟨[],?_,publicStores _ (by intro _ hx;cases hx)⟩
    unfold Quic.ConnDrain.RISCV64.expectedMemory
    rw [if_pos high]
    rfl
  · refine ⟨_,?_,interleavePlan e.geometry active (tempStores e s) (resultStores e s) k⟩
    unfold Quic.ConnDrain.RISCV64.expectedMemory
    rw [if_neg high]
    change memoryStores a s (interleave (ConnDrain.outcome (fun v => mappedBytes (Quic.CloseTimer.RISCV64.view (drainState a s).placement s) v 8) a.b.state (a.b.peer .linuxRV) a.b.now).2 (Quic.ConnDrain.RISCV64.scratch (drainState a s).call) (Quic.ConnDrain.RISCV64.scratchResult (drainState a s).placement (drainState a s).call) k) = _
    rw [i.result]

end Quic.FrameClose.RISCV64
