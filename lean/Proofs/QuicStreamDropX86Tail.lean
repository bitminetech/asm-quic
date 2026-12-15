import Proofs.QuicStreamDropX86Unique
import Proofs.QuicStreamDropJoint

namespace Quic.StreamDrop.X86_64

open X86 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}


variable {d : Links os.profile}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

theorem combine {w h : Address} {s u t : Cpu} {xs ys}
    (first : Steps w h xs s u) (last : Steps w h ys u t) : Steps w h (xs ++ ys) s t := by
  induction first with
  | stop => exact last
  | wrapper site pc live loaded _ ih => exact .wrapper site pc live loaded (ih last)
  | callee site pc live loaded _ ih => exact .callee site pc live loaded (ih last)

def clearTrace (p : Buffers) (stream : Nat) : List Event :=
  [⟨addr p.entry 62, 8, [(.write, p.state + BitVec.ofNat 64 (tailField stream), 8)]⟩,
   ⟨addr p.entry 70, 11, [(.write, p.state + BitVec.ofNat 64 (lostField stream), 8)]⟩] ++ flagTrace p stream

theorem clear_scope {p : Buffers} (geo : Geometry os.profile p) (stream : Nat)
    (fit : stream + 352 ≤ p.extent) :
    ∀ e ∈ clearTrace p stream, eventAllowed os.profile p e := by
  intro e mem
  simp only [clearTrace, flagTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact writeEvent geo 62 8 (by decide) (by decide) (Or.inl (state_inside geo.stateValid (off := tailField stream) (by unfold tailField; omega) (by decide)))
  · exact writeEvent geo 70 11 (by decide) (by decide) (Or.inl (state_inside geo.stateValid (off := lostField stream) (by unfold lostField; omega) (by decide)))
  · exact readEvent geo 81 8 (by decide) (by decide) (Or.inl (state_inside geo.stateValid (off := flagsField stream) (by unfold flagsField; omega) (by decide)))
  · exact plainEvent geo 89 2 (by decide) (by decide)

theorem prepare_scope {p : Buffers} (geo : Geometry os.profile p) :
    ∀ e ∈ receiveTrace p, eventAllowed os.profile p e := by
  intro e mem
  simp only [receiveTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact readEvent geo 91 4 (by decide) (by decide) (Or.inr (Or.inr (stack_inside geo (off := 8) (by decide) (by decide))))
  · exact plainEvent geo 95 3 (by decide) (by decide)
  · exact writeEvent geo 98 5 (by decide) (by decide) (Or.inr (writeStack geo 24 (by decide)))
  · exact plainEvent geo 103 5 (by decide) (by decide)
  · apply writeEvent geo 108 5 (by decide) (by decide) (Or.inr ?_)
    have fit := writeStack geo 0 (by decide)
    rw [show frame p + BitVec.ofNat 64 0 = frame p from BitVec.add_zero _] at fit
    exact fit

theorem clearTrace_away {p : Buffers} (geo : Geometry os.profile p) (stream : Nat) :
    ∀ e ∈ clearTrace p stream, e.pc ≠ p.heapEntry :=
  sites_away geo (show Sites p (clearTrace p stream) [62,70,81,89] from rfl) (by decide +kernel)

theorem receiveTrace_away {p : Buffers} (geo : Geometry os.profile p) :
    ∀ e ∈ receiveTrace p, e.pc ≠ p.heapEntry :=
  sites_away geo (show Sites p (receiveTrace p) [91,95,98,103,108] from rfl) (by decide +kernel)

theorem returnTrace_away {p : Buffers} (geo : Geometry os.profile p) :
    ∀ e ∈ returnTrace p, e.pc ≠ p.heapEntry :=
  sites_away geo (show Sites p (returnTrace p) [113,115,119] from rfl) (by decide +kernel)

end Quic.StreamDrop.X86_64
