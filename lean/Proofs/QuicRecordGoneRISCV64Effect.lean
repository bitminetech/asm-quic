import Proofs.QuicRecordGoneRISCV64Resume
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


variable {d : Children l} {i : Nat} {f : FrameCall} {old : List Nat}

theorem FrameStart.ackEffect (h : FrameStart a .ack s i) (e : Loaded l a)
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = true)
    (prior : Released (buffers a).extent (arena a s) old)
    {b : RefAcked.RISCV64.Invocation} (ctx : AckContext a d s b)
    (result : RefAcked.Registered.Outcome b.input (RefAcked.RISCV64.arena b t)) :
    ∃ freed, Apply (buffers a).extent (arena a s) f freed (arena a t) ∧
      Released (buffers a).extent (arena a t) (old ++ freed) := by
  have ref : (RefAcked.Registered.refOffset (mappedBytesView b.physical b.initial) (RefAcked.RISCV64.buffers b)).toNat =
      f.reference := by
    rw [ctx.storage,ctx.initial,ctx.physical]
    unfold RefAcked.Registered.refOffset
    change (RangesAdd.readWord (bytes a s) ((buffers a).arg .linuxRV).toNat).toNat = _
    rw [h.reference e atIndex,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (frame_small a.input e.geometry atIndex)]
  have before : Released (RefAcked.RISCV64.buffers b).extent
      (RefAcked.Registered.stateBytes (mappedBytesView b.physical b.initial) (RefAcked.RISCV64.buffers b)) old := by
    rw [ctx.storage,ctx.initial,ctx.physical];exact prior
  have effect := ack_progress mode ref before result
  unfold RefAcked.RISCV64.arena RefAcked.RISCV64.bytes at effect
  rw [ctx.storage,ctx.initial,ctx.physical] at effect
  exact effect

theorem FrameStart.lossEffect (h : FrameStart a .loss s i) (e : Loaded l a)
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = false)
    {b : RefLost.RISCV64.Invocation} (ctx : LossContext a d s b)
    (result : RefLost.Registered.Outcome b.input (RefLost.RISCV64.arena b t)) :
    Apply (buffers a).extent (arena a s) f [] (arena a t) := by
  have reqEq : RefLost.Registered.request (mappedBytesView b.physical b.initial) (RefLost.RISCV64.buffers b) = f.lost := by
    rw [ctx.storage,ctx.initial,ctx.physical]
    exact h.requestLoss e atIndex
  have effect : Same (RefLost.RISCV64.buffers b).extent (RefLost.RISCV64.arena b t)
      (RefLost.update (RefLost.Registered.stateBytes (mappedBytesView b.physical b.initial) (RefLost.RISCV64.buffers b))
        (RefLost.Registered.request (mappedBytesView b.physical b.initial) (RefLost.RISCV64.buffers b))) := result
  unfold RefLost.RISCV64.arena RefLost.RISCV64.bytes at effect
  rw [reqEq,ctx.storage,ctx.initial,ctx.physical] at effect
  exact .loss mode effect

end Quic.RecordGone.RISCV64