import Proofs.QuicRecordGoneCapacity
import Expected.QuicRecordGoneRISCV64Handlers
import Proofs.QuicRecordGoneRISCV64Arguments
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


variable {d : Children l} {i : Nat} {f : FrameCall}

theorem FrameStart.makeAck (h : FrameStart a .ack s i) (e : Loaded l a)
    (d : Children l) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = true) :
    ∃ b : RefAcked.RISCV64.Invocation, AckContext a d s b ∧
      b.input.offsets.length ≤ (buffers a).extent := by
  let p := buffers a
  let raw : RefAcked.Registered.Buffers :=
    ⟨(d.load .ack).actualEntry,reg s .x10,reg s .x11,reg s .x2,reg s .x1,p.extent⟩
  have eq : raw = ackBuffers (buffers a) d := by
    unfold raw ackBuffers
    rw [continuation_eq (bound_calls e d)]
    have state : reg s .x10 = p.state := by
      have eq : s.regs.get? .x10 = some (p.state) := h.stateArg
      unfold reg;rw [eq];rfl
    have arg : reg s .x11 = p.arg .linuxRV := by
      have eq : s.regs.get? .x11 = some (p.arg .linuxRV) := h.requestArg
      unfold reg;rw [eq];rfl
    have sp : reg s .x2 = frame p := by
      have eq : s.regs.get? .x2 = some (frame p) := h.sp
      unfold reg;rw [eq];rfl
    have ret : reg s .x1 = linkPC p .ack := by
      have eq : s.regs.get? .x1 = some (linkPC p .ack) := h.link
      unfold reg;rw [eq];rfl
    rw [state,arg,ret,sp]
    have child : (buffers a).childSP .linuxRV = frame p := BitVec.sub_zero _
    rw [child]
  have data := a.input.frame prev atIndex
  have fit := frame_small a.input e.geometry atIndex
  let admission : RefAcked.Registered.Input (bytes a s) raw := by
    rw [eq]
    apply FrameData.admitAck (f := f) d data _ fit mode
    unfold RefAcked.Registered.refOffset
    exact h.reference e atIndex
  exact ⟨⟨s,d.load .ack,p.extent,a.physical,a.footprint,(boundedAck admission).val⟩,
    ⟨rfl,rfl,eq,rfl,rfl⟩,(boundedAck admission).property⟩

theorem FrameStart.makeLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (d : Children l) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (atIndex : (frames a)[i]? = some f) (mode : f.acknowledged = false) :
    ∃ b : RefLost.RISCV64.Invocation, LossContext a d s b := by
  let p := buffers a
  let raw : RefLost.Registered.Buffers :=
    ⟨(d.load .loss).actualEntry,reg s .x10,reg s .x11,reg s .x2,reg s .x1,p.extent⟩
  have eq : raw = lossBuffers (buffers a) d := by
    unfold raw lossBuffers
    rw [continuation_eq (bound_calls e d)]
    have state : reg s .x10 = p.state := by
      have eq : s.regs.get? .x10 = some (p.state) := h.stateArg
      unfold reg;rw [eq];rfl
    have arg : reg s .x11 = p.arg .linuxRV := by
      have eq : s.regs.get? .x11 = some (p.arg .linuxRV) := h.requestArg
      unfold reg;rw [eq];rfl
    have sp : reg s .x2 = frame p := by
      have eq : s.regs.get? .x2 = some (frame p) := h.sp
      unfold reg;rw [eq];rfl
    have ret : reg s .x1 = linkPC p .loss := by
      have eq : s.regs.get? .x1 = some (linkPC p .loss) := h.link
      unfold reg;rw [eq];rfl
    rw [state,arg,ret,sp]
    have child : (buffers a).childSP .linuxRV = frame p := BitVec.sub_zero _
    rw [child]
  have data := a.input.frame prev atIndex
  have facts := get_frame _ _ atIndex
  have fit : f.connection < 2^64 := by
    have link : (conn a).toNat = f.connection := (conn_nat _ _).trans facts.1.symm
    rw [← link];exact (conn a).isLt
  have small : f.space < 3 := by
    have idx : (pn a).toNat = f.space := (index_eq _ _).trans facts.2.1.symm
    rw [← idx];exact index_bound a
  let admission : RefLost.Registered.Input (bytes a s) raw := by
    rw [eq]
    apply FrameData.admitLoss (f := f) d data _ fit small mode
    unfold RefLost.Registered.request
    exact h.requestLoss e atIndex
  exact ⟨⟨s,d.load .loss,p.extent,a.physical,a.footprint,admission⟩,rfl,rfl,eq,rfl,rfl⟩

end Quic.RecordGone.RISCV64