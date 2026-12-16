import Proofs.QuicRecordGoneARM64ChildCode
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


theorem FrameStart.loadAck (h : FrameStart a .ack s i) (e : Loaded l a)
    (z : SpaceEnv a d) (code : AckImage a d)
    {b : RefAcked.ARM64.Invocation os} (ctx : AckContext a d s b) :
    RefAcked.ARM64.Loaded (d.load .ack) b := by
  have bound := bound_calls e d
  have g := e.geometry
  have loan := ackLoan g
  have geo := bound.ack_geometry g (initial_align e) code.installed
  have incoming := bound.ack_incoming g (h.wrapper e z)
  have align := g.child_align (initial_align e)
  rw [child_sp] at align
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,destination bound];exact h.pc
  · rw [ctx.initial];exact h.running
  · rw [ctx.storage,ctx.initial];exact incoming
  · rw [ctx.initial]
    change reg s 30 = continuation (d.load .ack)
    rw [continuation_eq bound];exact h.link
  · rw [ctx.initial];exact h.imageAck code
  · rw [ctx.storage];exact geo
  · rw [ctx.initial,h.sp];cases os <;> exact align
  · rw [ctx.storage,ctx.initial]
    intro v n hit
    apply h.writes.readable
    apply e.readable
    rcases hit with data|arg|st
    · exact .inl data
    · exact .inr (.inr (g.stack_read (loan.insideArg arg)))
    · exact .inr (.inr (g.stack_read (loan.insideStack st)))
  · rw [ctx.storage,ctx.initial]
    intro v n hit
    rw [h.writes.writeable]
    exact e.writable v n (hit.imp_right (fun st => loan.insideWrite st))

theorem FrameStart.loadLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (z : SpaceEnv a d) (code : LossImage a d)
    {b : RefLost.ARM64.Invocation os} (ctx : LossContext a d s b) :
    RefLost.ARM64.Loaded (d.load .loss) b := by
  have bound := bound_calls e d
  have g := e.geometry
  have loan := lossLoan g
  have geo := bound.loss_geometry g (initial_align e) code.installed
  have incoming := bound.loss_incoming g (h.wrapper e z)
  have align := g.child_align (initial_align e)
  rw [child_sp] at align
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,destination bound];exact h.pc
  · rw [ctx.initial];exact h.running
  · rw [ctx.storage,ctx.initial];exact incoming
  · rw [ctx.initial]
    change reg s 30 = continuation (d.load .loss)
    rw [continuation_eq bound];exact h.link
  · rw [ctx.initial];exact h.imageLoss code
  · rw [ctx.storage];exact geo
  · rw [ctx.initial,h.sp];cases os <;> exact align
  · rw [ctx.storage,ctx.initial]
    intro v n hit
    apply h.writes.readable
    apply e.readable
    rcases hit with data|arg|st
    · exact .inl data
    · exact .inr (.inr (g.stack_read (loan.insideArg arg)))
    · exact .inr (.inr (g.stack_read (loan.insideStack st)))
  · rw [ctx.storage,ctx.initial]
    intro v n hit
    rw [h.writes.writeable]
    exact e.writable v n (hit.imp_right (fun st => loan.insideWrite st))

end Quic.RecordGone.ARM64