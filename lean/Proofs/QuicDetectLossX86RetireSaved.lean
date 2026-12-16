import Proofs.QuicDetectLossSeparate
import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossX86RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RetireExecute
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

variable {b len : Nat}

theorem Spills.childWrite {m t : Mem} (h : Spills p s m) (g : Geometry os.profile p)
    (loan : Loan os.profile p b len)
    (w : MemoryFrame (nestedMutable os.profile p b) m t) :
    Spills p s t ∧ ∀ i : Nat, i+8 ≤ 168 →
      t.readSize .q (slot p i) = m.readSize .q (slot p i) := by
  have keep (i : Nat) (size : i+8 ≤ 176) (fit : inside (p.stackRead os.profile) (slot p i) 8) :
      t.readSize .q (slot p i) = m.readSize .q (slot p i) := by
    apply w.read64
    have bound : i+8 ≤ ownSize os.profile + os.profile.stack := by cases os <;> exact size
    have base : p.frameBase os.profile = frame p := frame_base os p
    intro j hj
    have good := g.slot_clear loan (i := i) (by rw [base];exact fit) bound hj
    rw [base] at good
    exact good
  refine ⟨?_,fun i hi => keep i (by omega) (g.stack_read (frameScope g i 8 hi (by decide)))⟩
  exact ⟨(keep 160 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedrbx,
    (keep 152 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedrbp,
    (keep 144 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr12,
    (keep 136 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr13,
    (keep 128 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr14,
    (keep 120 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr15,
    (keep 168 (by decide) (returnRoom g)).trans h.link⟩

end Quic.DetectLoss.Machine.X86_64
