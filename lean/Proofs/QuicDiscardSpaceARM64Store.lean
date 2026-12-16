import Proofs.QuicDiscardSpaceARM64Prior
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



theorem frameScope (g : Geometry os.profile p) (i w : Nat)
    (fit : i+w ≤ 112) (pos : 0 < w) :
    inside (p.stackWrite os.profile) (slot p i) w :=
  stack_room g i w fit pos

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
    (keep 56 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved24,
    (keep 64 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved25,
    (keep 72 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved26,
    (keep 80 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved27,
    (keep 88 (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved28⟩

theorem Control.store {orig : Bytes} (h : Control a s) (e : Loaded l a)
    (prior : View (buffers a) (arena a s) orig)
    {v : Address} {d : Nat} (f : Field (buffers a) v d) (w : Address)
    (mem : t.mem = s.mem.write64 v w)
    (running : t.status = .Running) (sp : t.sp = frame (buffers a)) (fixed : Fixed a t) :
    Control a t ∧ View (buffers a) (arena a t) (StreamLost.writeWord orig d w) := by
  have writes : MemoryFrame (buffers a).ram.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ fun _ hi => offset_in e.geometry.stateValid (f.area e.geometry) hi
  exact ⟨⟨running,sp,fixed,h.saved.stateWrite e.geometry writes,
    h.writes.trans (writes.weaken fun _ => Or.inl)⟩,word_effect prior e f w mem⟩

end Quic.DiscardSpace.Machine.ARM64
