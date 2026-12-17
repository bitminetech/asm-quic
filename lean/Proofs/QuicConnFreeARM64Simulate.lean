import Proofs.QuicConnFreeARM64Iteration
import Proofs.QuicConnFreeARM64Inspect
import Proofs.QuicConnFreeARM64Countdown
import Proofs.QuicConnFreeARM64Loops
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

def atPhase (a : Invocation os) (ph : Phase) (m : Bytes) (s : State) : Prop :=
  match ph with
  | .enter => s = a.initial ∧ m = original a
  | .returned => Done a m s
  | _ => Ready a ph m s

theorem simulate (e : Loaded load a) {ph op next out}
    (step : Segment a.input.layout (buffers a).extent a.input.fields ph m op next out)
    (here : atPhase a ph m s) :
    ∃ t, Runs a (trace (publicKey a.input) op) s t ∧ atPhase a next out t ∧
      NestedBound os.profile (buffers a) a.input.layout op := by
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

end Quic.ConnFree.ARM64
