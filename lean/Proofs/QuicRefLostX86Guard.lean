import Proofs.QuicRefLostProtect
import Proofs.QuicRefLostX86Invoke
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {z : LossLink d}

theorem Spills.childWrite {m t : Mem} (h : Spills p s m) (g : Geometry os.profile p)
    (w : MemoryFrame (lossWrites os.profile p) m t) : Spills p s t := by
  have keep (i : Nat) (size : i+8 ≤ 80) (fit : inside (p.stackRead os.profile) (slot p i) 8) :
      t.readSize .q (slot p i) = m.readSize .q (slot p i) := by
    apply w.read64
    have bound : i+8 ≤ ownSize os.profile + os.profile.stack := by cases os <;> exact size
    have base : p.frameBase os.profile = frame p := frame_base os p
    intro j hj
    have good := g.slot_clear (i := i) (by rw [base];exact fit) bound hj
    rw [base] at good
    exact good
  exact ⟨(keep 64 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedrbx,
    (keep 56 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedrbp,
    (keep 48 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr12,
    (keep 40 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedr13,
    (keep 72 (by decide) (returnRoom g)).trans h.link⟩

end Quic.RefLost.X86_64
