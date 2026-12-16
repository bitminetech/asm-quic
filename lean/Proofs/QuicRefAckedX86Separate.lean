import Proofs.QuicRefAckedSeparate
import Expected.QuicRefAckedX86RawChild
import Proofs.QuicRefAckedReclaim
import Proofs.QuicStreamAckedX86
import Proofs.QuicRefAckedX86ChildRun
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {links : StreamAcked.Registered.Children (d.load .stream)}
variable {i : StreamAcked.Registered.Input (bytes s.mem) (streamArgs a d s)}
variable {eng : StreamAcked.Registered.Engines links (streamArgs a d s)}



theorem Spills.childWrite {m t : Mem} (h : Spills p s m) (g : Geometry os.profile p)
    (w : MemoryFrame (StreamAcked.Registered.mutable os.profile (streamBuffers d p)) m t) : Spills p s t := by
  have keep (i : Nat) (size : i+8 ≤ 64) (fit : inside (p.stackRead os.profile) (slot p i) 8) :
      t.readSize .q (slot p i) = m.readSize .q (slot p i) := by
    apply w.read64
    have bound : i+8 ≤ ownSize os.profile + os.profile.stack := by cases os <;> exact size
    have base : p.frameBase os.profile = frame p := frame_base os p
    intro j hj
    have good := g.slot_clear d (i := i) (by rw [base];exact fit) bound hj
    rw [base] at good
    exact good
  exact ⟨(keep 48 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedrbx,
    (keep 40 (by decide) (g.stack_read (frameScope g _ 8 (by decide) (by decide)))).trans h.savedrbp,
    (keep 56 (by decide) (returnRoom g)).trans h.link⟩


theorem StreamStart.after (h : StreamStart a s) (e : Loaded l a)
    (ev : StreamAcked.X86_64.Returned (streamInvoke a d s i) t) :
    Control a t ∧ AtSite a t (resumeOffset .stream) := by
  have g := e.geometry
  have b := bound_calls e d
  have w : MemoryFrame (StreamAcked.Registered.mutable os.profile (streamArgs a d s))
      s.mem t.mem := ev.writes
  rw [h.args e d] at w
  have saved := h.saved.childWrite g w
  have wr := h.writes.trans (w.weaken fun _ hit => g.lift_write hit)
  have pc := ev.pc
  change t.rip = (streamArgs a d s).ret at pc
  rw [h.args e d] at pc
  change t.rip = continuation (d.load .stream) at pc
  rw [continuation_eq b] at pc
  refine ⟨⟨ev.live,?_,⟨ev.other.trans h.fixed.1,?_,?_,?_,?_⟩,saved,wr⟩,pc⟩
  · change t.regs.rsp = _
    have sp : t.regs.rsp = s.regs.rsp + 8 := ev.sp
    rw [sp,h.sp,BitVec.sub_add_cancel]
  · exact (ev.regs .r12 (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans h.fixed.2.1
  · exact (ev.regs .r13 (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans h.fixed.2.2.1
  · exact (ev.regs .r14 (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans h.fixed.2.2.2.1
  · exact (ev.regs .r15 (by unfold Quic.HeapFree.X86_64.preserved;decide)).trans h.fixed.2.2.2.2

end Quic.RefAcked.X86_64
