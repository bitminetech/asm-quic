import Proofs.QuicRecordGoneCapacity
import Expected.QuicRecordGoneARM64Handlers
import Proofs.QuicRecordGoneARM64Arguments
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


variable {d : Children l} {i : Nat} {f : FrameCall}


theorem FrameStart.makeAck (h : FrameStart a .ack s i) (e : Loaded l a)
    (d : Children l) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = true) :
    ∃ b : RefAcked.ARM64.Invocation os, AckContext a d s b ∧
      b.input.offsets.length ≤ (buffers a).extent := by
  let p := buffers a
  let raw : RefAcked.Registered.Buffers :=
    ⟨(d.load .ack).actualEntry,reg s 0,reg s 1,s.sp,reg s 30,p.extent⟩
  have eq : raw = ackBuffers (buffers a) d := by
    unfold raw ackBuffers
    rw [continuation_eq (bound_calls e d)]
    rw [h.stateArg,h.requestArg,h.link,h.sp,child_sp]
  have data := a.input.frame prev atIndex
  have fit := frame_small a.input e.geometry atIndex
  let admission : RefAcked.Registered.Input (bytes s.mem) raw := by
    rw [eq]
    apply FrameData.admitAck (f := f) d data _ fit mode
    unfold RefAcked.Registered.refOffset
    exact h.reference e atIndex
  exact ⟨⟨s,d.load .ack,p.extent,(boundedAck admission).val⟩,
    ⟨rfl,rfl,eq⟩,(boundedAck admission).property⟩

theorem FrameStart.makeLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (d : Children l) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = false) :
    ∃ b : RefLost.ARM64.Invocation os, LossContext a d s b := by
  let p := buffers a
  let raw : RefLost.Registered.Buffers :=
    ⟨(d.load .loss).actualEntry,reg s 0,reg s 1,s.sp,reg s 30,p.extent⟩
  have eq : raw = lossBuffers (buffers a) d := by
    unfold raw lossBuffers
    rw [continuation_eq (bound_calls e d)]
    rw [h.stateArg,h.requestArg,h.link,h.sp,child_sp]
  have data := a.input.frame prev atIndex
  have facts := get_frame _ _ atIndex
  have fit : f.connection < 2^64 := by
    have link : (conn a).toNat = f.connection := (conn_nat _ _).trans facts.1.symm
    rw [← link];exact (conn a).isLt
  have small : f.space < 3 := by
    have idx : (pn a).toNat = f.space := (index_eq _ _).trans facts.2.1.symm
    rw [← idx];exact index_bound a
  let admission : RefLost.Registered.Input (bytes s.mem) raw := by
    rw [eq]
    apply FrameData.admitLoss (f := f) d data _ fit small mode
    unfold RefLost.Registered.request
    exact h.requestLoss e atIndex
  exact ⟨⟨s,d.load .loss,p.extent,admission⟩,rfl,rfl,eq⟩

end Quic.RecordGone.ARM64