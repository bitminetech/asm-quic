import Expected.QuicRecordGoneARM64ChildEnv
import Proofs.QuicRefAckedARM64Complete
import Proofs.QuicRefLostARM64Complete
import Proofs.QuicRecordGoneARM64Load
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


variable {d : Children l} {i : Nat} {f : FrameCall} {y : HandlerEnv a d}

theorem FrameStart.stable {k} (h : FrameStart a k s i) : Stable a s :=
  ⟨h.writes.outside,h.writes.perm⟩

theorem FrameStart.readyAck (h : FrameStart a .ack s i) (e : Loaded l a)
    (z : SpaceEnv a d) (code : AckImage a d) (y : HandlerEnv a d)
    {b : RefAcked.ARM64.Invocation os} (ctx : AckContext a d s b) :
    RefAcked.ARM64.Ready (d.load .ack) b (y.ack ctx h.stable).deploy := by
  let g := y.ack ctx h.stable
  exact ⟨h.loadAck e z code ctx,g.find,g.reset,g.stream⟩

theorem FrameStart.runAck (h : FrameStart a .ack s i) (e : Loaded l a)
    (z : SpaceEnv a d) (code : AckImage a d) (y : HandlerEnv a d) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = true) :
    ∃ log t, AckRun y s log t ∧ log.count ≤ 2176 + 2448 * (buffers a).extent ∧
      ∃ b, ∃ ctx : AckContext a d s b,
      RefAcked.ARM64.Completed b (y.ack ctx h.stable).deploy log t := by
  obtain ⟨b,ctx,bound⟩ := h.makeAck e d prev atIndex mode
  have ready := h.readyAck e z code y ctx
  obtain ⟨log,t,done⟩ := RefAcked.ARM64.total ready
  exact ⟨log,t,⟨b,ctx,h.stable,ready,done.path,done.path.raw ready.loaded done.abi⟩,
    Nat.le_trans done.limit (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _),b,ctx,done⟩

theorem AckRun.raw {log} (h : AckRun y s log t) : ackRaw y s t := by
  obtain ⟨b,ctx,v,_,_,run⟩ := h
  exact ⟨b,ctx,v,run⟩

theorem FrameStart.readyLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (z : SpaceEnv a d) (code : LossImage a d) (y : HandlerEnv a d)
    {b : RefLost.ARM64.Invocation os} (ctx : LossContext a d s b) :
    RefLost.ARM64.Ready (d.load .loss) b (y.loss ctx h.stable).deploy := by
  let g := y.loss ctx h.stable
  exact ⟨h.loadLoss e z code ctx,g.find,g.space⟩

theorem FrameStart.runLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (z : SpaceEnv a d) (code : LossImage a d) (y : HandlerEnv a d) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = false) :
    ∃ log t, LossRun y s log t ∧ ∃ b, ∃ ctx : LossContext a d s b,
      RefLost.ARM64.Completed b (y.loss ctx h.stable).deploy log t := by
  obtain ⟨b,ctx⟩ := h.makeLoss e d prev atIndex mode
  have ready := h.readyLoss e z code y ctx
  obtain ⟨log,t,done⟩ := RefLost.ARM64.total ready
  exact ⟨log,t,⟨b,ctx,h.stable,ready,done.path,done.path.raw ready.loaded done.abi⟩,b,ctx,done⟩

theorem LossRun.raw {log} (h : LossRun y s log t) : lossRaw y s t := by
  obtain ⟨b,ctx,v,_,_,run⟩ := h
  exact ⟨b,ctx,v,run⟩

end Quic.RecordGone.ARM64