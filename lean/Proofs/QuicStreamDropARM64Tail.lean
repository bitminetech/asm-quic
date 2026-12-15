import Proofs.QuicStreamDropARM64Unique
import Proofs.QuicStreamDropJoint

namespace Quic.StreamDrop.ARM64

open Arm64 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc.Registered (offset_in)


open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes)
set_option maxHeartbeats 2400000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : State}

variable {d : Links os.profile}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

theorem combine {w h : Address} {s u t : State} {xs ys}
    (first : Steps w h xs s u) (last : Steps w h ys u t) : Steps w h (xs ++ ys) s t := by
  induction first with
  | stop => exact last
  | wrapper pc step _ ih => exact .wrapper pc step (ih last)
  | callee pc step _ ih => exact .callee pc step (ih last)

def clearTrace (p : Buffers) (stream : Nat) : List Event :=
  [⟨pcAt p 64, 4, [(.write, p.state + BitVec.ofNat 64 (tailField stream), 8)]⟩,
   ⟨pcAt p 68, 4, [(.write, p.state + BitVec.ofNat 64 (lostField stream), 8)]⟩] ++ flagTrace p stream

theorem clear_scope {p : Buffers} (geo : Geometry os.profile p) (stream : Nat)
    (fit : stream + 352 ≤ p.extent) :
    ∀ e ∈ clearTrace p stream, eventAllowed os.profile p e := by
  intro e mem
  simp only [clearTrace, flagTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact writeEvent geo 64 (by decide) (Or.inl (state_inside geo.stateValid (off := tailField stream) (by unfold tailField; omega) (by decide)))
  · exact writeEvent geo 68 (by decide) (Or.inl (state_inside geo.stateValid (off := lostField stream) (by unfold lostField; omega) (by decide)))
  · exact readEvent geo 72 (by decide) (Or.inl (state_inside geo.stateValid (off := flagsField stream) (by unfold flagsField; omega) (by decide)))
  · exact plainEvent geo 76 (by decide)
  · exact plainEvent geo 80 (by decide)

theorem prepare_scope {p : Buffers} (geo : Geometry os.profile p) :
    ∀ e ∈ receiveTrace p, eventAllowed os.profile p e := by
  intro e mem
  simp only [receiveTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact readEvent geo 84 (by decide) (Or.inr (Or.inr (stack_inside geo (off := 16) (by decide) (by decide))))
  · exact plainEvent geo 88 (by decide)
  · apply writeEvent geo 92 (by decide) (Or.inr ?_)
    rw [stackWrite_arm, ← stackRead_arm]
    exact stack_inside geo (off := 32) (by decide) (by decide)
  · exact plainEvent geo 96 (by decide)
  · exact plainEvent geo 100 (by decide)

theorem clearTrace_away {p : Buffers} (geo : Geometry os.profile p) (stream : Nat) :
    ∀ e ∈ clearTrace p stream, e.pc ≠ p.heapEntry :=
  sites_away geo (show Sites p (clearTrace p stream) [64,68,72,76,80] from rfl) (by decide +kernel)

theorem receiveTrace_away {p : Buffers} (geo : Geometry os.profile p) :
    ∀ e ∈ receiveTrace p, e.pc ≠ p.heapEntry :=
  sites_away geo (show Sites p (receiveTrace p) [84,88,92,96,100] from rfl) (by decide +kernel)

theorem returnTrace_away {p : Buffers} (geo : Geometry os.profile p) :
    ∀ e ∈ returnTrace p, e.pc ≠ p.heapEntry :=
  sites_away geo (show Sites p (returnTrace p) [104,108,112] from rfl) (by decide +kernel)

end Quic.StreamDrop.ARM64
