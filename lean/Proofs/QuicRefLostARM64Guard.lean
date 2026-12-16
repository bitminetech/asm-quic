import Proofs.QuicRefLostProtect
import Proofs.QuicRefLostARM64Invoke
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l} {z : LossLink d}

theorem Spills.childWrite {m t : Memory} (h : Spills p s m) (g : Geometry os.profile p)
    (w : MemoryFrame (lossWrites os.profile p) m t) : Spills p s t := by
  have keep (i : Nat) (size : i+8 ≤ 96) (fit : inside (p.stackRead os.profile) (slot p i) 8) :
      t.read64 (slot p i) = m.read64 (slot p i) := by
    apply w.read64
    have bound : i+8 ≤ ownSize os.profile + os.profile.stack := by cases os <;> exact size
    have base : p.frameBase os.profile = frame p := frame_base os p
    intro j hj
    have good := g.slot_clear (i := i) (by rw [base];exact fit) bound hj
    rw [base] at good
    exact good
  exact ⟨(keep 0 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved29,
    (keep 8 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved30,
    (keep 16 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved19,
    (keep 24 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved20,
    (keep 32 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved21,
    (keep 40 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved22,
    (keep 48 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved23,
    (keep 56 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.saved24⟩


end Quic.RefLost.ARM64
