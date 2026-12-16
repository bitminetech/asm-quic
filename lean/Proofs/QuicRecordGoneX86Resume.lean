import Proofs.QuicRecordGoneX86Saved
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {i : Nat}

theorem FrameStart.resume {k : Site} {depth len : Nat} (h : FrameStart a k s i)
    (e : Loaded l a) (loan : Loan os.profile (buffers a) depth len)
    (w : MemoryFrame (nestedMutable os.profile (buffers a) depth) s.mem t.mem)
    (pc : t.rip = linkPC (buffers a) k)
    (live : t.ms = none) (sp : t.regs.rsp = s.regs.rsp + 8) (other : ambient t = ambient s)
    (regs : ∀ j, HeapFree.X86_64.preserved j → t.regs.get j = s.regs.get j) :
    Cursor a t i (resumeOffset k) := by
  have saved := h.saved.childWrite e.geometry loan w
  have wr := h.writes.trans (w.weaken fun _ hit => loan.lift_write hit)
  rw [h.sp,BitVec.sub_add_cancel] at sp
  exact ⟨⟨live,sp,other.trans h.fixed,saved.1,wr⟩,pc,
    (regs .r15 (by unfold HeapFree.X86_64.preserved;decide)).trans h.base,
    (regs .rbp (by unfold HeapFree.X86_64.preserved;decide)).trans h.recPtr,
    (regs .rbx (by unfold HeapFree.X86_64.preserved;decide)).trans h.connPtr,
    (regs .r12 (by unfold HeapFree.X86_64.preserved;decide)).trans h.ack,
    saved.2.1.trans h.cursor,
    saved.2.2.trans h.remaining⟩

theorem FrameStart.afterAck (h : FrameStart a .ack s i) (e : Loaded l a)
    {b : RefAcked.X86_64.Invocation os} (ctx : AckContext a d s b) (ev : RefAcked.X86_64.Returned b t) :
    Cursor a t i (resumeOffset .ack) := by
  have w := ev.writes
  rw [ctx.storage,ctx.initial] at w
  have pc := ev.pc
  rw [ctx.storage] at pc
  change t.rip = continuation (d.load .ack) at pc
  rw [continuation_eq (bound_calls e d)] at pc
  have regs := ev.regs
  have sp := ev.sp
  have rest := ev.other
  rw [ctx.initial] at regs sp rest
  exact h.resume e (ackLoan e.geometry) w pc ev.live sp rest regs

theorem FrameStart.afterLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    {b : RefLost.X86_64.Invocation os} (ctx : LossContext a d s b) (ev : RefLost.X86_64.Returned b t) :
    Cursor a t i (resumeOffset .loss) := by
  have w := ev.writes
  rw [ctx.storage,ctx.initial] at w
  have pc := ev.pc
  rw [ctx.storage] at pc
  change t.rip = continuation (d.load .loss) at pc
  rw [continuation_eq (bound_calls e d)] at pc
  have regs := ev.regs
  have sp := ev.sp
  have rest := ev.other
  rw [ctx.initial] at regs sp rest
  exact h.resume e (lossLoan e.geometry) w pc ev.live sp rest regs

end Quic.RecordGone.X86_64