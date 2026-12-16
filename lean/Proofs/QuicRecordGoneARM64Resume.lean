import Proofs.QuicRecordGoneARM64Saved
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {i : Nat}

theorem FrameStart.resume {k : Site} {depth len : Nat} (h : FrameStart a k s i)
    (e : Loaded l a) (loan : Loan os.profile (buffers a) depth len)
    (w : MemoryFrame (nestedMutable os.profile (buffers a) depth) s.mem t.mem)
    (pc : t.pc = linkPC (buffers a) k)
    (live : t.status = .Running) (sp : t.sp = s.sp) (vec : t.vregs = s.vregs)
    (regs : ∀ j : BitVec 5, 18 ≤ j.toNat → t.regs.read j = s.regs.read j) :
    Cursor a t i (resumeOffset k) := by
  have saved := h.saved.childWrite e.geometry loan w
  have wr := h.writes.trans (w.weaken fun _ hit => loan.lift_write hit)
  have fixed : Fixed a t := by
    refine ⟨vec.trans h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    exact (regs j hi).trans (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30)
  exact ⟨⟨live,sp.trans h.sp,fixed,saved,wr⟩,pc,
    (regs 27 (by decide)).trans h.base,
    (regs 20 (by decide)).trans h.recPtr,
    (regs 19 (by decide)).trans h.connPtr,
    (regs 21 (by decide)).trans h.ack,
    (regs 22 (by decide)).trans h.detail,
    (regs 25 (by decide)).trans h.cursor,
    (regs 24 (by decide)).trans h.remaining⟩

theorem FrameStart.afterAck (h : FrameStart a .ack s i) (e : Loaded l a)
    {b : RefAcked.ARM64.Invocation os} (ctx : AckContext a d s b) (ev : RefAcked.ARM64.Returned b t) :
    Cursor a t i (resumeOffset .ack) := by
  have w := ev.writes
  rw [ctx.storage,ctx.initial] at w
  have pc := ev.pc
  rw [ctx.storage] at pc
  change t.pc = continuation (d.load .ack) at pc
  rw [continuation_eq (bound_calls e d)] at pc
  have regs := ev.regs
  have sp := ev.sp
  have rest := ev.vec
  rw [ctx.initial] at regs sp rest
  exact h.resume e (ackLoan e.geometry) w pc ev.live sp rest regs

theorem FrameStart.afterLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    {b : RefLost.ARM64.Invocation os} (ctx : LossContext a d s b) (ev : RefLost.ARM64.Returned b t) :
    Cursor a t i (resumeOffset .loss) := by
  have w := ev.writes
  rw [ctx.storage,ctx.initial] at w
  have pc := ev.pc
  rw [ctx.storage] at pc
  change t.pc = continuation (d.load .loss) at pc
  rw [continuation_eq (bound_calls e d)] at pc
  have regs := ev.regs
  have sp := ev.sp
  have rest := ev.vec
  rw [ctx.initial] at regs sp rest
  exact h.resume e (lossLoan e.geometry) w pc ev.live sp rest regs

end Quic.RecordGone.ARM64