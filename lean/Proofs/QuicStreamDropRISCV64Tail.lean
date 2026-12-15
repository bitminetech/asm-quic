import Proofs.QuicStreamDropRISCV64Unique
import Proofs.QuicStreamDropJoint

noncomputable section
namespace Quic.StreamDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}




variable {d : Links .linuxRV}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

theorem combine {w h : Address} {s u t : RAMMachine} {xs ys}
    (first : Steps w h xs s u) (last : Steps w h ys u t) : Steps w h (xs ++ ys) s t := by
  induction first with
  | stop => exact last
  | wrapper site pc executed _ ih => exact .wrapper site pc executed (ih last)
  | callee site pc executed _ ih => exact .callee site pc executed (ih last)

def clearTrace (p : Buffers) (stream : Nat) : List Event :=
  [event p 48 [(.write, ptr p (tailField stream), 8)],
   event p 52 [(.write, ptr p (lostField stream), 8)]] ++ flagTrace p stream

theorem clear_scope {p : Buffers} (geo : Geometry .linuxRV p) (stream : Nat)
    (fit : stream + 352 ≤ p.extent) :
    ∀ e ∈ clearTrace p stream, eventAllowed .linuxRV p e := by
  intro e mem
  simp only [clearTrace, flagTrace, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact writeEvent geo 48 (by decide) (Or.inl (stateFit geo (d := tailField stream) (by unfold tailField; omega)).1)
  · exact writeEvent geo 52 (by decide) (Or.inl (stateFit geo (d := lostField stream) (by unfold lostField; omega)).1)
  · exact readEvent geo 56 (by decide) (Or.inl (stateFit geo (d := flagsField stream) (by unfold flagsField; omega)).1)
  · exact plainEvent geo 60 (by decide)
  · exact plainEvent geo 64 (by decide)

theorem prepare_scope {p : Buffers} (geo : Geometry .linuxRV p) :
    ∀ e ∈ receiveTrace p, eventAllowed .linuxRV p e := by
  intro e mem
  simp only [receiveTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact readEvent geo 68 (by decide) (Or.inr (Or.inr (stackFit geo (d := 0) (by decide)).1))
  · exact plainEvent geo 70 (by decide)
  · exact writeEvent geo 74 (by decide) (Or.inr (stackFit geo (d := 16) (by decide)).1)
  · exact plainEvent geo 76 (by decide)
  · exact plainEvent geo 78 (by decide)

theorem clearTrace_away {p : Buffers} (geo : Geometry .linuxRV p) (stream : Nat) :
    ∀ e ∈ clearTrace p stream, e.pc ≠ p.heapEntry :=
  sites_away geo (show Sites p (clearTrace p stream) [48,52,56,60,64] from rfl) (by decide +kernel)

theorem receiveTrace_away {p : Buffers} (geo : Geometry .linuxRV p) :
    ∀ e ∈ receiveTrace p, e.pc ≠ p.heapEntry :=
  sites_away geo (show Sites p (receiveTrace p) [68,70,74,76,78] from rfl) (by decide +kernel)

theorem returnTrace_away {p : Buffers} (geo : Geometry .linuxRV p) :
    ∀ e ∈ returnTrace p, e.pc ≠ p.heapEntry :=
  sites_away geo (show Sites p (returnTrace p) [82,84,86,88] from rfl) (by decide +kernel)

end Quic.StreamDrop.RISCV64
