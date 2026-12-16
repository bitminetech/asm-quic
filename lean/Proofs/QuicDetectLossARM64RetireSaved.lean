import Proofs.QuicDetectLossSeparate
import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossARM64RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RetireExecute
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

variable {b len : Nat}

theorem Spills.childWrite {m t : Memory} (h : Spills p s m) (g : Geometry os.profile p)
    (loan : Loan os.profile p b len)
    (w : MemoryFrame (nestedMutable os.profile p b) m t) :
    Spills p s t ∧ ∀ i : Nat, i+8 ≤ 176 →
      t.read64 (slot p i) = m.read64 (slot p i) := by
  have keep (i : Nat) (size : i+8 ≤ 176) (fit : inside (p.stackRead os.profile) (slot p i) 8) :
      t.read64 (slot p i) = m.read64 (slot p i) := by
    apply w.read64
    have bound : i+8 ≤ ownSize os.profile + os.profile.stack := by cases os <;> exact size
    have base : p.frameBase os.profile = frame p := frame_base os p
    intro j hj
    have good := g.slot_clear loan (i := i) (by rw [base];exact fit) bound hj
    rw [base] at good
    exact good
  refine ⟨?_,fun i hi => keep i (by omega) (g.stack_read (frameScope g i 8 hi (by decide)))⟩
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

end Quic.DetectLoss.Machine.ARM64
