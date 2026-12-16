import Proofs.QuicDiscardSpaceChildFrame
import Proofs.QuicDiscardSpaceARM64RecordGround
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
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


theorem Spills.child {m t : Memory} (h : Spills p s m) (g : Geometry os.profile p)
    (w : MemoryFrame (childWrite os.profile p) m t) : Spills p s t := by
  have keep (i : Nat) (bound : i + 8 ≤ 112) (fit : inside (p.stackRead os.profile) (slot p i) 8) :
      t.read64 (slot p i) = m.read64 (slot p i) := by
    apply w.read64
    intro j hj
    have front : slot p i = p.frameBase os.profile + BitVec.ofNat 64 i := by rw [frame_base os];rfl
    rw [front] at fit ⊢
    exact child_protect g (by cases os <;> exact bound) fit hj
  exact ⟨(keep 0 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved29,
    (keep 8 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved30,
    (keep 16 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved19,
    (keep 24 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved20,
    (keep 32 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved21,
    (keep 40 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved22,
    (keep 48 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved23,
    (keep 56 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved24,
    (keep 64 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved25,
    (keep 72 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved26,
    (keep 80 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved27,
    (keep 88 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved28⟩


end Quic.DiscardSpace.Machine.ARM64
