import Proofs.QuicRecordGoneX86Resume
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


variable {d : Children l} {i : Nat} {f : FrameCall} {old : List Nat}

theorem FrameStart.ackEffect (h : FrameStart a .ack s i) (e : Loaded l a)
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = true)
    (prior : Released (buffers a).extent (arena a s) old)
    {b : RefAcked.X86_64.Invocation os} (ctx : AckContext a d s b)
    (result : RefAcked.Registered.Outcome b.input (RefAcked.X86_64.arena b t)) :
    ∃ freed, Apply (buffers a).extent (arena a s) f freed (arena a t) ∧
      Released (buffers a).extent (arena a t) (old ++ freed) := by
  have ref : (RefAcked.Registered.refOffset (bytes b.initial.mem) (RefAcked.X86_64.buffers b)).toNat =
      f.reference := by
    rw [ctx.storage,ctx.initial]
    unfold RefAcked.Registered.refOffset
    change (RangesAdd.readWord (bytes s.mem) ((buffers a).arg os.profile).toNat).toNat = _
    rw [h.reference e atIndex,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (frame_small a.input e.geometry atIndex)]
  have before : Released (RefAcked.X86_64.buffers b).extent
      (RefAcked.Registered.stateBytes (bytes b.initial.mem) (RefAcked.X86_64.buffers b)) old := by
    rw [ctx.storage,ctx.initial];exact prior
  have effect := ack_progress mode ref before result
  unfold RefAcked.X86_64.arena at effect
  rw [ctx.storage,ctx.initial] at effect
  exact effect

theorem FrameStart.lossEffect (h : FrameStart a .loss s i) (e : Loaded l a)
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = false)
    {b : RefLost.X86_64.Invocation os} (ctx : LossContext a d s b)
    (result : RefLost.Registered.Outcome b.input (RefLost.X86_64.arena b t)) :
    Apply (buffers a).extent (arena a s) f [] (arena a t) := by
  have reqEq : RefLost.Registered.request (bytes b.initial.mem) (RefLost.X86_64.buffers b) = f.lost := by
    rw [ctx.storage,ctx.initial]
    exact h.requestLoss e atIndex
  have effect : Same (RefLost.X86_64.buffers b).extent (RefLost.X86_64.arena b t)
      (RefLost.update (RefLost.Registered.stateBytes (bytes b.initial.mem) (RefLost.X86_64.buffers b))
        (RefLost.Registered.request (bytes b.initial.mem) (RefLost.X86_64.buffers b))) := result
  unfold RefLost.X86_64.arena at effect
  rw [reqEq,ctx.storage,ctx.initial] at effect
  exact .loss mode effect

end Quic.RecordGone.X86_64