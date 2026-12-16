import Expected.QuicRecordGoneX86ChildEnv
import Proofs.QuicRefAckedX86Complete
import Proofs.QuicRefLostX86Complete
import Proofs.QuicRecordGoneX86Load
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


variable {d : Children l} {i : Nat} {f : FrameCall} {y : HandlerEnv a d}

theorem FrameStart.stable {k} (h : FrameStart a k s i) : Stable a s :=
  h.writes

theorem FrameStart.readyAck (h : FrameStart a .ack s i) (e : Loaded l a)
    (code : AckImage a d) (y : HandlerEnv a d)
    {b : RefAcked.X86_64.Invocation os} (ctx : AckContext a d s b) :
    RefAcked.X86_64.Ready (d.load .ack) b (y.ack ctx h.stable).deploy := by
  let g := y.ack ctx h.stable
  exact ⟨h.loadAck e code ctx,g.find,g.reset,g.stream⟩

theorem FrameStart.runAck (h : FrameStart a .ack s i) (e : Loaded l a)
    (code : AckImage a d) (y : HandlerEnv a d) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = true) :
    ∃ log t, AckRun y s log t ∧ log.count ≤ 2176 + 2448 * (buffers a).extent ∧
      ∃ b, ∃ ctx : AckContext a d s b,
      RefAcked.X86_64.Completed b (y.ack ctx h.stable).deploy log t := by
  obtain ⟨b,ctx,bound⟩ := h.makeAck e d prev atIndex mode
  have ready := h.readyAck e code y ctx
  obtain ⟨log,t,done⟩ := RefAcked.X86_64.total ready
  exact ⟨log,t,⟨b,ctx,h.stable,ready,done.path,done.path.raw ready.loaded done.abi⟩,
    Nat.le_trans done.limit (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _),b,ctx,done⟩

theorem AckRun.raw {log} (h : AckRun y s log t) : ackRaw y s t := by
  obtain ⟨b,ctx,v,_,_,run⟩ := h
  exact ⟨b,ctx,v,run⟩

theorem FrameStart.readyLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (code : LossImage a d) (y : HandlerEnv a d)
    {b : RefLost.X86_64.Invocation os} (ctx : LossContext a d s b) :
    RefLost.X86_64.Ready (d.load .loss) b (y.loss ctx h.stable).deploy := by
  let g := y.loss ctx h.stable
  exact ⟨h.loadLoss e code ctx,g.find,g.space⟩

theorem FrameStart.runLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (code : LossImage a d) (y : HandlerEnv a d) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = false) :
    ∃ log t, LossRun y s log t ∧ ∃ b, ∃ ctx : LossContext a d s b,
      RefLost.X86_64.Completed b (y.loss ctx h.stable).deploy log t := by
  obtain ⟨b,ctx⟩ := h.makeLoss e d prev atIndex mode
  have ready := h.readyLoss e code y ctx
  obtain ⟨log,t,done⟩ := RefLost.X86_64.total ready
  exact ⟨log,t,⟨b,ctx,h.stable,ready,done.path,done.path.raw ready.loaded done.abi⟩,b,ctx,done⟩

theorem LossRun.raw {log} (h : LossRun y s log t) : lossRaw y s t := by
  obtain ⟨b,ctx,v,_,_,run⟩ := h
  exact ⟨b,ctx,v,run⟩

end Quic.RecordGone.X86_64