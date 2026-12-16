import Proofs.QuicRefAckedSeparate
import Expected.QuicRefAckedARM64RawChild
import Proofs.QuicRefAckedReclaim
import Proofs.QuicStreamAckedARM64
import Proofs.QuicRefAckedARM64ChildRun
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
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l} {links : StreamAcked.Registered.Children (d.load .stream)}
variable {i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)}
variable {eng : StreamAcked.Registered.Engines links (streamArgs a d s)}



theorem Spills.childWrite {m t : Memory} (h : Spills p s m) (g : Geometry os.profile p)
    (w : MemoryFrame (StreamAcked.Registered.mutable os.profile (streamBuffers d p)) m t) : Spills p s t := by
  have keep (i : Nat) (size : i+8 ≤ 96) (fit : inside (p.stackRead os.profile) (slot p i) 8) :
      t.read64 (slot p i) = m.read64 (slot p i) := by
    apply w.read64
    have bound : i+8 ≤ ownSize os.profile + os.profile.stack := by cases os <;> exact size
    have base : p.frameBase os.profile = frame p := frame_base os p
    intro j hj
    have good := g.slot_clear d (i := i) (by rw [base];exact fit) bound hj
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


theorem StreamStart.after (h : StreamStart a s) (e : Loaded l a)
    (ev : StreamAcked.ARM64.Returned (streamInvoke a d s i) t) :
    Control a t ∧ AtSite a t (resumeOffset .stream) := by
  have g := e.geometry
  have b := bound_calls e d
  have w : MemoryFrame (StreamAcked.Registered.mutable os.profile (streamArgs a d s))
      s.mem t.mem := ev.writes
  rw [h.args e d] at w
  have saved := h.saved.childWrite g w
  have wr := h.writes.trans (w.weaken fun _ hit => g.lift_write hit)
  have pc := ev.pc
  change t.pc = (streamArgs a d s).ret at pc
  rw [h.args e d] at pc
  change t.pc = continuation (d.load .stream) at pc
  rw [continuation_eq b] at pc
  refine ⟨⟨ev.live,ev.sp.trans h.sp,⟨ev.vec.trans h.fixed.1,?_⟩,saved,wr⟩,pc⟩
  intro j hi n19 n20 n21 n22 n23 n24 n29 n30
  exact (ev.regs j hi).trans (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30)

end Quic.RefAcked.ARM64
