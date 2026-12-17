import Proofs.QuicConnFreeRISCV64Iteration
import Proofs.QuicConnFreeRISCV64Inspect
import Proofs.QuicConnFreeRISCV64Countdown
import Proofs.QuicConnFreeRISCV64Loops
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

def atPhase (a : Invocation) (ph : Phase) (m : Bytes) (s : RAMMachine) : Prop :=
  match ph with
  | .enter => s = a.initial ∧ m = original a
  | .returned => Done a m s
  | _ => Ready a ph m s

theorem simulate (e : Loaded load a) {ph op next out}
    (step : Segment a.input.layout (buffers a).extent a.input.fields ph m op next out)
    (here : atPhase a ph m s) :
    ∃ t, Runs a (trace (publicKey a.input) op) s t ∧ atPhase a next out t ∧
      NestedBound .linuxRV (buffers a) a.input.layout op := by
  cases step with
  | enter =>
    obtain ⟨rfl,rfl⟩ := here
    obtain ⟨t,ran,ctl,pc⟩ := enter e
    exact ⟨t,ran,⟨ctl,pc,trivial⟩,trivial⟩
  | inspect read =>
    obtain ⟨t,ran,ready⟩ := inspect e here read
    refine ⟨t,ran,?_,trivial⟩
    by_cases empty : a.input.fields.ring = 0
    · simp only [sentBranch,if_pos empty] at ready ⊢; exact ready
    by_cases none : a.input.fields.history = 0
    · simp only [sentBranch,if_neg empty,if_pos none] at ready ⊢; exact ready
    · simp only [sentBranch,if_neg empty,if_neg none] at ready ⊢; exact ready
  | call heap arg valid =>
    have active : Ready a ph m s := by
      cases arg <;> exact here
    obtain ⟨t,ran,ready⟩ := release e active heap arg valid
    refine ⟨t,ran,?_,trivial⟩
    cases arg <;> exact ready
  | spaces =>
    obtain ⟨t,ran,ready⟩ := spaces e here
    exact ⟨t,ran,ready,trivial⟩
  | clear ok =>
    obtain ⟨t,ran,ready⟩ := clear_space e here ok
    refine ⟨t,ran,?_,trivial⟩
    unfold afterSpace at ready ⊢
    split <;> rename_i test <;> simp [test] at ready <;> exact ready
  | head read =>
    obtain ⟨t,ran,ready⟩ := head e here read
    exact ⟨t,ran,ready,trivial⟩
  | stream input remove => exact stream_iteration e here input remove
  | exit =>
    obtain ⟨t,ran,done⟩ := leave e here
    exact ⟨t,ran,done,trivial⟩

end Quic.ConnFree.RISCV64
