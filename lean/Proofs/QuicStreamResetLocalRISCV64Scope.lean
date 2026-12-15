import Proofs.QuicStreamResetLocalRISCV64Restore
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {p : Buffers}

theorem width_bound (pc : Address) (i : Nat) :
    0 < fetchWidth pc i ∧ fetchWidth pc i ≤ 4 := by
  unfold fetchWidth
  split <;> decide

theorem wrapperInside (geo : Geometry .linuxRV p) (off : Nat) (fit : off + 4 ≤ 72) :
    inside (p.code .linuxRV) (address p.entry off) (fetchWidth (address p.entry off) off) := by
  have b := width_bound (address p.entry off) off
  exact inside_offset geo.codeValid (Nat.le_trans (Nat.add_le_add_left b.2 off) fit) b.1

theorem plainEvent (geo : Geometry .linuxRV p) (off : Nat) (fit : off + 4 ≤ 72) :
    eventAllowed .linuxRV p (event p off) :=
  ⟨wrapperInside geo off fit, by simp [event]⟩

theorem readEvent (geo : Geometry .linuxRV p) (off : Nat) (fit : off + 4 ≤ 72) {v : Address}
    (data : inside p.stateRegion v 8 ∨ inside p.offsetRegion v 8 ∨ inside p.errorRegion v 8 ∨ inside (p.stackRead .linuxRV) v 8) :
    eventAllowed .linuxRV p (event p off [(.read, v, 8)]) := by
  refine ⟨wrapperInside geo off fit, ?_⟩
  intro op member
  cases List.mem_singleton.mp member
  exact data

theorem writeEvent (geo : Geometry .linuxRV p) (off : Nat) (fit : off + 4 ≤ 72) {v : Address}
    (data : inside p.stateRegion v 8 ∨ inside p.stackWrite v 8) :
    eventAllowed .linuxRV p (event p off [(.write, v, 8)]) := by
  refine ⟨wrapperInside geo off fit, ?_⟩
  intro op member
  cases List.mem_singleton.mp member
  exact data


theorem lastEvent (geo : Geometry .linuxRV p) (aligned : p.entry.toNat % 4 = 0) :
    eventAllowed .linuxRV p (event p 70) := by
  have fit : (p.entry + BitVec.ofNat 64 70).toNat = p.entry.toNat + 70 :=
    offset_nat geo.codeValid (d := 70) (w := 2) (by decide : 70 + 2 ≤ 72) (by decide)
  have odd : (address p.entry 70).toNat % 4 ≠ 0 := by
    rw [address,fit]; omega
  have width : fetchWidth (address p.entry 70) 70 = 2 := by
    rw [fetchWidth,word_aligned_of_toNat,decide_eq_false odd]; rfl
  refine ⟨?_,by simp [event]⟩
  change inside (p.code .linuxRV) (address p.entry 70) (fetchWidth (address p.entry 70) 70)
  rw [width]
  exact inside_offset geo.codeValid (d := 70) (by decide : 70 + 2 ≤ 72) (by decide)

theorem decision_scope (geo : Geometry .linuxRV p) (stream : Nat)
    (codeFit : codeField stream + 8 ≤ p.extent) (flagFit : StreamDrop.flagsField stream + 8 ≤ p.extent) :
    ∀ e ∈ decisionTrace p stream, eventAllowed .linuxRV p e := by
  intro e mem
  simp only [decisionTrace,recordTrace,prefixTrace, List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact plainEvent geo 0 (by decide)
  · exact writeEvent geo 2 (by decide) (Or.inr (geo.stackInside (d := 8) (by decide)))
  · exact readEvent geo 4 (by decide) (Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))
  · exact plainEvent geo 6 (by decide)
  · exact readEvent geo 8 (by decide) (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)))
  · exact writeEvent geo 10 (by decide) (Or.inl (geo.stateInside codeFit))
  · exact readEvent geo 12 (by decide) (Or.inl (geo.stateInside flagFit))
  · exact plainEvent geo 16 (by decide)
  · exact plainEvent geo 18 (by decide)
  · exact plainEvent geo 20 (by decide)
  · exact plainEvent geo 22 (by decide)
  · exact plainEvent geo 26 (by decide)

theorem update_scope (geo : Geometry .linuxRV p) (stream : Nat)
    (flagFit : StreamDrop.flagsField stream + 8 ≤ p.extent) (done : Bool) :
    ∀ e ∈ updateTrace p stream done ++ [callEvent p], eventAllowed .linuxRV p e := by
  intro e mem
  cases done
  · simp only [updateTrace,callEvent,Bool.false_eq_true,if_false, List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact plainEvent geo 30 (by decide)
    · exact plainEvent geo 32 (by decide)
    · exact plainEvent geo 36 (by decide)
    · exact plainEvent geo 40 (by decide)
    · exact plainEvent geo 44 (by decide)
    · exact plainEvent geo 48 (by decide)
    · exact plainEvent geo 52 (by decide)
    · exact writeEvent geo 56 (by decide) (Or.inl (geo.stateInside flagFit))
    · exact plainEvent geo 60 (by decide)
  · simp only [updateTrace,callEvent,if_true, List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact plainEvent geo 30 (by decide)
    · exact plainEvent geo 32 (by decide)
    · exact plainEvent geo 36 (by decide)
    · exact plainEvent geo 40 (by decide)
    · exact plainEvent geo 44 (by decide)
    · exact plainEvent geo 52 (by decide)
    · exact writeEvent geo 56 (by decide) (Or.inl (geo.stateInside flagFit))
    · exact plainEvent geo 60 (by decide)

theorem return_scope (geo : Geometry .linuxRV p) (aligned : p.entry.toNat % 4 = 0) :
    ∀ e ∈ returnTrace p, eventAllowed .linuxRV p e := by
  intro e mem
  have retFit := (stackFit geo (d := 8) (by decide)).1
  simp only [returnTrace, List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact plainEvent geo 64 (by decide)
  · exact readEvent geo 66 (by decide) (Or.inr (Or.inr (Or.inr retFit)))
  · exact plainEvent geo 68 (by decide)
  · exact lastEvent geo aligned

end Quic.StreamResetLocal.RISCV64
