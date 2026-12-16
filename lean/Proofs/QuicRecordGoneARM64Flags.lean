import Proofs.QuicRecordGoneBits
import Proofs.QuicRecordGoneARM64Clear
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


def inFlightTrace (p : Buffers) : List Event :=
  [⟨p.entry+60,4,[]⟩,⟨p.entry+64,4,[]⟩]

theorem inFlight_run (e : Loaded l a) {m : Bytes} (h : Ledger a s 60 m) :
    ∃ t, Steps (buffers a).entry (inFlightTrace (buffers a)) s t ∧
      Ledger a t (if inFlight (arena a a.initial) (req a) then 68 else 88) m := by
  let p := buffers a
  have image := h.image e
  have bit : (reg s 22 &&& 67108864 != 0) = inFlight (arena a a.initial) (req a) := by
    rw [h.detail]
    exact inFlight_test _ _
  let u := scalar s 15
  let t := scalar u 16
  have pc : u.pc = p.entry + 64 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨15,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨16,by decide⟩ image h.running pc trivial (.stop t))
  have z : (!u.pstate.z) = inFlight (arena a a.initial) (req a) := bit
  have br : t = if u.pstate.z then u.setPC (u.pc + 24) else u.advancePC := rfl
  refine ⟨t,path,?_⟩
  rw [br,← z]
  cases test : u.pstate.z
  · refine ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,h.ack,h.detail,h.view⟩
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  · refine ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,h.ack,h.detail,h.view⟩
    change u.pc + 24 = _
    rw [pc,BitVec.add_assoc];rfl


def elicitingTrace (p : Buffers) : List Event :=
  [⟨p.entry+88,4,[]⟩,⟨p.entry+92,4,[]⟩]

theorem eliciting_run (e : Loaded l a) {m : Bytes} (h : Ledger a s 88 m) :
    ∃ t, Steps (buffers a).entry (elicitingTrace (buffers a)) s t ∧
      Ledger a t (if eliciting (arena a a.initial) (req a) then 96 else 140) m := by
  let p := buffers a
  have image := h.image e
  have bit : (reg s 22 &&& 33554432 != 0) = eliciting (arena a a.initial) (req a) := by
    rw [h.detail]
    exact eliciting_test _ _
  let u := scalar s 22
  let t := scalar u 23
  have pc : u.pc = p.entry + 92 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨22,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨23,by decide⟩ image h.running pc trivial (.stop t))
  have z : (!u.pstate.z) = eliciting (arena a a.initial) (req a) := bit
  have br : t = if u.pstate.z then u.setPC (u.pc + 48) else u.advancePC := rfl
  refine ⟨t,path,?_⟩
  rw [br,← z]
  cases test : u.pstate.z
  · refine ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,h.ack,h.detail,h.view⟩
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  · refine ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,h.ack,h.detail,h.view⟩
    change u.pc + 48 = _
    rw [pc,BitVec.add_assoc];rfl

end Quic.RecordGone.ARM64