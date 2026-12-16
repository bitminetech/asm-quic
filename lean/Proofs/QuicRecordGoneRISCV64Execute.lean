import Expected.QuicRecordGoneRISCV64ChildEnv
import Proofs.QuicRefAckedRISCV64Complete
import Proofs.QuicRefLostRISCV64Complete
import Proofs.QuicRecordGoneRISCV64Load
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {i : Nat} {f : FrameCall} {y : HandlerEnv a d}

theorem FrameStart.stable {k} (h : FrameStart a k s i) : Stable a s :=
  h.fixed

theorem FrameStart.readyAck (h : FrameStart a .ack s i) (e : Loaded l a)
    (code : AckImage a d) (y : HandlerEnv a d)
    {b : RefAcked.RISCV64.Invocation} (ctx : AckContext a d s b) :
    RefAcked.RISCV64.Ready (d.load .ack) b (y.ack ctx h.stable).deploy := by
  let g := y.ack ctx h.stable
  refine ⟨h.loadAck e code ctx,?_,g.reset,g.stream⟩
  intro r member
  rw [ctx.initial]
  apply h.scratch
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem FrameStart.runAck (h : FrameStart a .ack s i) (e : Loaded l a)
    (code : AckImage a d) (y : HandlerEnv a d) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = true) :
    ∃ log t, AckRun y s log t ∧ log.count ≤ 2176 + 2448 * (buffers a).extent ∧
      ∃ b, ∃ ctx : AckContext a d s b,
      RefAcked.RISCV64.Completed b (y.ack ctx h.stable).deploy log t := by
  obtain ⟨b,ctx,bound⟩ := h.makeAck e d prev atIndex mode
  have ready := h.readyAck e code y ctx
  obtain ⟨log,t,done⟩ := RefAcked.RISCV64.total ready
  exact ⟨log,t,⟨b,ctx,h.stable,ready,done.path,done.path.raw ready.loaded done.abi⟩,
    Nat.le_trans done.limit (Nat.add_le_add_left (Nat.mul_le_mul_left _ bound) _),b,ctx,done⟩

theorem AckRun.raw {log} (h : AckRun y s log t) : ackRaw y s t := by
  obtain ⟨b,ctx,v,_,_,run⟩ := h
  exact ⟨b,ctx,v,run⟩

theorem FrameStart.readyLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (code : LossImage a d) (y : HandlerEnv a d)
    {b : RefLost.RISCV64.Invocation} (ctx : LossContext a d s b) :
    RefLost.RISCV64.Ready (d.load .loss) b (y.loss ctx h.stable).deploy := by
  let g := y.loss ctx h.stable
  refine ⟨h.loadLoss e code ctx,?_⟩
  intro r member
  rw [ctx.initial]
  apply h.scratch
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem FrameStart.runLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (code : LossImage a d) (y : HandlerEnv a d) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = false) :
    ∃ log t, LossRun y s log t ∧ ∃ b, ∃ ctx : LossContext a d s b,
      RefLost.RISCV64.Completed b (y.loss ctx h.stable).deploy log t := by
  obtain ⟨b,ctx⟩ := h.makeLoss e d prev atIndex mode
  have ready := h.readyLoss e code y ctx
  obtain ⟨log,t,done⟩ := RefLost.RISCV64.total ready
  exact ⟨log,t,⟨b,ctx,h.stable,ready,done.path,done.path.raw ready.loaded done.abi⟩,b,ctx,done⟩

theorem LossRun.raw {log} (h : LossRun y s log t) : lossRaw y s t := by
  obtain ⟨b,ctx,v,_,_,run⟩ := h
  exact ⟨b,ctx,v,run⟩

end Quic.RecordGone.RISCV64