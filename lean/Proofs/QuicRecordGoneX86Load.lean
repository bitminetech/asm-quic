import Proofs.QuicRecordGoneX86ChildCode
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


theorem FrameStart.loadAck (h : FrameStart a .ack s i) (e : Loaded l a)
    (code : AckImage a d)
    {b : RefAcked.X86_64.Invocation os} (ctx : AckContext a d s b) :
    RefAcked.X86_64.Loaded (d.load .ack) b := by
  have bound := bound_calls e d
  have g := e.geometry
  have loan := ackLoan g
  have geo := bound.ack_geometry g (initial_align e) code.installed
  have incoming := bound.ack_incoming g (h.wrapper e)
  have align := g.child_align (initial_align e)
  rw [child_sp] at align
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,destination bound];exact h.pc
  · rw [ctx.initial];exact h.running
  · rw [ctx.storage,ctx.initial];exact incoming
  · rw [ctx.storage];rfl
  · rw [ctx.initial];exact h.imageAck code
  · rw [ctx.storage];exact geo
  · rw [ctx.initial,h.sp];cases os <;> exact align
  · rw [ctx.initial];exact (congrArg Prod.fst h.fixed).trans e.directionClear
  · rw [ctx.storage,ctx.executable];exact code.executable
  · exact (e.codeExecutable _ (bound.within .ack)).2
  · rw [ctx.storage,ctx.readable]
    intro v hit
    apply e.readable
    rcases hit with data|arg|st
    · exact .inl data
    · exact .inr (.inr (stack_in (loan.arg_mem arg)))
    · exact .inr (.inr (stack_in (loan.stack_mem st)))
  · rw [ctx.storage,ctx.writable]
    intro v hit
    apply e.writable
    refine hit.imp_right fun st => loan.stack_mem ⟨st.1,?_⟩
    exact Nat.lt_of_lt_of_le st.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)

theorem FrameStart.loadLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (code : LossImage a d)
    {b : RefLost.X86_64.Invocation os} (ctx : LossContext a d s b) :
    RefLost.X86_64.Loaded (d.load .loss) b := by
  have bound := bound_calls e d
  have g := e.geometry
  have loan := lossLoan g
  have geo := bound.loss_geometry g (initial_align e) code.installed
  have incoming := bound.loss_incoming g (h.wrapper e)
  have align := g.child_align (initial_align e)
  rw [child_sp] at align
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,destination bound];exact h.pc
  · rw [ctx.initial];exact h.running
  · rw [ctx.storage,ctx.initial];exact incoming
  · rw [ctx.storage];rfl
  · rw [ctx.initial];exact h.imageLoss code
  · rw [ctx.storage];exact geo
  · rw [ctx.initial,h.sp];cases os <;> exact align
  · rw [ctx.initial];exact (congrArg Prod.fst h.fixed).trans e.directionClear
  · rw [ctx.storage,ctx.executable];exact code.executable
  · exact (e.codeExecutable _ (bound.within .loss)).2
  · rw [ctx.storage,ctx.readable]
    intro v hit
    apply e.readable
    rcases hit with data|arg|st
    · exact .inl data
    · exact .inr (.inr (stack_in (loan.arg_mem arg)))
    · exact .inr (.inr (stack_in (loan.stack_mem st)))
  · rw [ctx.storage,ctx.writable]
    intro v hit
    apply e.writable
    refine hit.imp_right fun st => loan.stack_mem ⟨st.1,?_⟩
    exact Nat.lt_of_lt_of_le st.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)

end Quic.RecordGone.X86_64