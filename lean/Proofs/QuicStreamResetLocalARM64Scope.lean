import Proofs.QuicStreamResetLocalARM64Restore
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalARM64Entry

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State} {p : Buffers}

theorem wrapperInside {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off : Nat)
    (fit : off + 4 ≤ 84) : inside (p.code os.profile) ((p.entry + BitVec.ofNat 64 off)) 4 :=
  inside_offset geo.codeValid (by change off + 4 ≤ (p.code os.profile).size; rwa [code_size]) (by decide)

theorem plainEvent {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off : Nat)
    (fit : off + 4 ≤ 84) : eventAllowed os.profile p ⟨(p.entry + BitVec.ofNat 64 off), 4, []⟩ :=
  ⟨wrapperInside geo off fit, by simp⟩

theorem readEvent {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off : Nat)
    (fit : off + 4 ≤ 84) {v : Address} {n : Nat}
    (data : inside p.stateRegion v n ∨ inside p.offsetRegion v n ∨ inside p.errorRegion v n ∨ inside (p.stackRead os.profile) v n) :
    eventAllowed os.profile p ⟨(p.entry + BitVec.ofNat 64 off), 4, [(.read, v, n)]⟩ := by
  refine ⟨wrapperInside geo off fit, ?_⟩
  intro op member
  cases List.mem_singleton.mp member
  exact data

theorem writeEvent {os : OS} {p : Buffers} (geo : Geometry os.profile p) (off : Nat)
    (fit : off + 4 ≤ 84) {v : Address} {n : Nat}
    (data : inside p.stateRegion v n ∨ inside p.stackWrite v n) :
    eventAllowed os.profile p ⟨(p.entry + BitVec.ofNat 64 off), 4, [(.write, v, n)]⟩ := by
  refine ⟨wrapperInside geo off fit, ?_⟩
  intro op member
  cases List.mem_singleton.mp member
  exact data


theorem decision_scope (geo : Geometry os.profile p) (stream : Nat)
    (codeFit : codeField stream + 8 ≤ p.extent) (flagFit : StreamDrop.flagsField stream + 8 ≤ p.extent) :
    ∀ e ∈ decisionTrace p stream, eventAllowed os.profile p e := by
  intro e mem
  simp only [decisionTrace,recordTrace,prefixTrace, List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact writeEvent geo 0 (by decide) (Or.inr ⟨Nat.le_refl _,Nat.le_refl _⟩)
  · exact plainEvent geo 4 (by decide)
  · exact readEvent geo 8 (by decide) (Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))
  · exact plainEvent geo 12 (by decide)
  · exact readEvent geo 16 (by decide) (Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)))
  · exact writeEvent geo 20 (by decide) (Or.inl (geo.stateInside codeFit))
  · exact readEvent geo 24 (by decide) (Or.inl (geo.stateInside flagFit))
  · exact plainEvent geo 28 (by decide)
  · exact plainEvent geo 32 (by decide)

theorem update_scope (geo : Geometry os.profile p) (stream : Nat)
    (flagFit : StreamDrop.flagsField stream + 8 ≤ p.extent) (done : Bool) :
    ∀ e ∈ updateTrace p stream done ++ [callEvent p], eventAllowed os.profile p e := by
  intro e mem
  cases done
  · simp only [updateTrace,callEvent,Bool.false_eq_true,if_false, List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact plainEvent geo 36 (by decide)
    · exact plainEvent geo 40 (by decide)
    · exact plainEvent geo 44 (by decide)
    · exact plainEvent geo 48 (by decide)
    · exact plainEvent geo 52 (by decide)
    · exact plainEvent geo 56 (by decide)
    · exact plainEvent geo 60 (by decide)
    · exact writeEvent geo 64 (by decide) (Or.inl (geo.stateInside flagFit))
    · exact plainEvent geo 68 (by decide)
  · simp only [updateTrace,callEvent,if_true, List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact plainEvent geo 36 (by decide)
    · exact plainEvent geo 40 (by decide)
    · exact plainEvent geo 44 (by decide)
    · exact plainEvent geo 48 (by decide)
    · exact plainEvent geo 60 (by decide)
    · exact writeEvent geo 64 (by decide) (Or.inl (geo.stateInside flagFit))
    · exact plainEvent geo 68 (by decide)

theorem return_scope (geo : Geometry os.profile p) :
    ∀ e ∈ returnTrace p, eventAllowed os.profile p e := by
  intro e mem
  have retFit : inside (p.stackRead os.profile) p.frame 16 :=
    ⟨Nat.le_refl _,by change p.frame.toNat + 16 ≤ p.frame.toNat + (16 + os.profile.stack); omega⟩
  simp only [returnTrace, List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact plainEvent geo 72 (by decide)
  · exact readEvent geo 76 (by decide) (Or.inr (Or.inr (Or.inr retFit)))
  · exact plainEvent geo 80 (by decide)

end Quic.StreamResetLocal.ARM64
