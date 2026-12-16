import Proofs.QuicDiscardSpaceChildFrame
import Proofs.QuicDiscardSpaceX86RecordGround
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


theorem Spills.child {m t : Mem} (h : Spills p s m) (g : Geometry os.profile p)
    (w : MemoryFrame (childWrite os.profile p) m t) : Spills p s t := by
  have keep (i : Nat) (bound : i + 8 ≤ 112) (fit : inside (p.stackRead os.profile) (slot p i) 8) :
      t.readSize .q (slot p i) = m.readSize .q (slot p i) := by
    apply w.read64
    intro j hj
    have front : slot p i = p.frameBase os.profile + BitVec.ofNat 64 i := by rw [frame_base os];rfl
    rw [front] at fit ⊢
    exact child_protect g (by cases os <;> exact bound) fit hj
  exact ⟨(keep 96 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedrbx,
    (keep 88 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedrbp,
    (keep 80 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr12,
    (keep 72 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr13,
    (keep 64 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr14,
    (keep 56 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr15,
    (keep 104 (by decide) (returnRoom g)).trans h.link⟩


end Quic.DiscardSpace.Machine.X86_64
