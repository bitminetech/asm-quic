import Proofs.QuicRefAckedARM64MarkEvidence
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




theorem Spills.stateWrite {m t : Memory} (h : Spills p s m) (g : Geometry os.profile p)
    (w : MemoryFrame p.ram.Contains m t) : Spills p s t := by
  have keep (i : Nat) (fit : inside (p.stackRead os.profile) (slot p i) 8) :
      t.read64 (slot p i) = m.read64 (slot p i) := by
    apply w.read64
    exact fun _ hi hit => g.stateApart _ hit (offset_in g.stackValid fit hi)
  exact ⟨(keep 0 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved29,
    (keep 8 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved30,
    (keep 16 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved19,
    (keep 24 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved20,
    (keep 32 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved21,
    (keep 40 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved22,
    (keep 48 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved23,
    (keep 56 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved24⟩

theorem MarkEvidence.fixed (ev : MarkEvidence a s t) (h : MarkStart a s) : Fixed a t := by
  refine ⟨(congrArg State.vregs ev.ambient).trans h.fixed.1,?_⟩
  intro j hi n19 n20 n21 n22 n23 n24 n29 n30
  refine Eq.trans (ev.keeps j ?_ ?_) (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30)
  all_goals intro bad;subst j;contradiction

theorem MarkEvidence.after (ev : MarkEvidence a s t) (e : Loaded l a) (h : MarkStart a s)
    (f : FlagSlot (buffers a) (answer a)) :
    Control a t ∧ AtSite a t (resumeOffset .reset) ∧
    View (buffers a) (arena a t) (resetSlot (arena a a.initial) (answer a).toNat) := by
  have g := e.geometry
  have w : MemoryFrame (buffers a).ram.Contains s.mem t.mem := by
    rw [ev.mem]
    exact MemoryFrame.word _ _ _ fun _ hi => offset_in g.stateValid f.area hi
  have wr := h.writes.trans (w.weaken fun _ => Or.inl)
  refine ⟨⟨ev.live,ev.sp.trans h.sp,ev.fixed h,h.saved.stateWrite g w,wr⟩,
    ev.pc,h.effect e f ev.mem⟩

end Quic.RefAcked.ARM64
