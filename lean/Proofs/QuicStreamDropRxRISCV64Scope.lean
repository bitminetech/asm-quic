import Proofs.QuicStreamDropRxRISCV64Trace

noncomputable section
namespace Quic.StreamDropRx.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDropRx.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}


open Quic.HeapFree.Registered (Linked Leases)
open Quic.HeapFree.RISCV64 (imageBytes siteWrite siteRead LoadedEntry)
open Quic.HeapFree (allocatedBlock after writes)

theorem wrapperInside (geo : Geometry .linuxRV p) (off : Nat) (fit : off + 4 ≤ 58) :
    inside (p.code .linuxRV) (address p.entry off) (fetchWidth (address p.entry off) off) := by
  have b := width_bound (address p.entry off) off
  exact inside_offset geo.codeValid (Nat.le_trans (Nat.add_le_add_left b.2 off) fit) b.1

theorem plainEvent (geo : Geometry .linuxRV p) (off : Nat) (fit : off + 4 ≤ 58) :
    eventAllowed .linuxRV p (event p off) :=
  ⟨Or.inl (wrapperInside geo off fit), by simp [event]⟩

theorem readEvent (geo : Geometry .linuxRV p) (off : Nat) (fit : off + 4 ≤ 58) {v : Address}
    (data : inside p.stateRegion v 8 ∨ inside p.offsetRegion v 8 ∨ inside (p.stackRead .linuxRV) v 8) :
    eventAllowed .linuxRV p (event p off [(.read, v, 8)]) := by
  refine ⟨Or.inl (wrapperInside geo off fit), ?_⟩
  intro op member
  cases List.mem_singleton.mp member
  exact data

theorem writeEvent (geo : Geometry .linuxRV p) (off : Nat) (fit : off + 4 ≤ 58) {v : Address}
    (data : inside p.stateRegion v 8 ∨ inside (p.stackWrite .linuxRV) v 8) :
    eventAllowed .linuxRV p (event p off [(.write, v, 8)]) := by
  refine ⟨Or.inl (wrapperInside geo off fit), ?_⟩
  intro op member
  cases List.mem_singleton.mp member
  exact data

theorem prologue_scope (geo : Geometry .linuxRV p) :
    ∀ e ∈ startTrace p, eventAllowed .linuxRV p e := by
  intro e mem
  simp only [startTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact plainEvent geo 0 (by decide)
  · exact writeEvent geo 2 (by decide) (Or.inr (stackFit geo (d := 24) (by decide)).1)
  · exact readEvent geo 4 (by decide) (Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))
  · exact plainEvent geo 8 (by decide)
  · exact writeEvent geo 10 (by decide) (Or.inr (stackFit geo (d := 0) (by decide)).1)
  · exact writeEvent geo 12 (by decide) (Or.inr (stackFit geo (d := 8) (by decide)).1)

theorem test_scope (geo : Geometry .linuxRV p) (stream : Nat) (fit : headField stream + 8 ≤ p.extent) :
    ∀ e ∈ testTrace p stream, eventAllowed .linuxRV p e := by
  intro e mem
  simp only [testTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact readEvent geo 14 (by decide) (Or.inr (Or.inr (stackFit geo (d := 8) (by decide)).1))
  · exact readEvent geo 16 (by decide) (Or.inl (stateFit geo fit).1)
  · exact plainEvent geo 20 (by decide)

theorem return_scope (geo : Geometry .linuxRV p) :
    ∀ e ∈ returnTrace p, eventAllowed .linuxRV p e := by
  intro e mem
  simp only [returnTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact plainEvent geo 48 (by decide)
  · exact readEvent geo 50 (by decide) (Or.inr (Or.inr (stackFit geo (d := 24) (by decide)).1))
  · exact plainEvent geo 52 (by decide)
  · exact plainEvent geo 54 (by decide)

theorem detach_scope (geo : Geometry .linuxRV p) (stream off : Nat) (fit : headField stream + 8 ≤ p.extent) (ok : off + 8 ≤ p.extent) :
    ∀ e ∈ detachTrace p stream off, eventAllowed .linuxRV p e := by
  intro e mem
  simp only [detachTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact readEvent geo 24 (by decide) (Or.inr (Or.inr (stackFit geo (d := 0) (by decide)).1))
  · exact plainEvent geo 26 (by decide)
  · exact readEvent geo 30 (by decide) (Or.inl (stateFit geo ok).1)
  · exact writeEvent geo 34 (by decide) (Or.inl (stateFit geo fit).1)
  · exact writeEvent geo 38 (by decide) (Or.inr (stackFit geo (d := 16) (by decide)).1)
  · exact plainEvent geo 40 (by decide)
  · exact plainEvent geo 42 (by decide)

theorem liftScope (geo : Geometry .linuxRV p)
    {e : Event} (safe : Quic.HeapFree.Registered.permitted (traceBuffers p) imageBytes.length 0 e) :
    eventAllowed .linuxRV p e := by
  refine ⟨Or.inr safe.1, ?_⟩
  intro op member
  obtain ⟨kind, addr, n⟩ := op
  have fit := safe.2 _ member
  cases kind with
  | write => exact Or.inl fit
  | read =>
    rcases fit with state | offset | stack
    · exact Or.inl state
    · have off := (stackFit geo (d := 16) (by decide)).1
      exact Or.inr (Or.inr ⟨Nat.le_trans off.1 offset.1, Nat.le_trans offset.2 off.2⟩)
    · have atFrame := (stackFit geo (d := 0) (by decide)).1
      rw [slot,show frame p + BitVec.ofNat 64 0 = frame p from BitVec.add_zero _] at atFrame
      exact Or.inr (Or.inr ⟨Nat.le_trans atFrame.1 stack.1,
        Nat.le_trans stack.2 (Nat.le_trans (Nat.le_add_right _ 8) atFrame.2)⟩)

end Quic.StreamDropRx.RISCV64
