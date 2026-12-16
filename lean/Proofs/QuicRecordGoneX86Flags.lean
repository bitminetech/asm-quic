import Proofs.QuicRecordGoneBits
import Proofs.QuicRecordGoneX86Clear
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


def inFlightTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 51,7,[]⟩,⟨addr p.entry 58,2,[]⟩]

theorem inFlight_run (e : Loaded l a) (targets : Targets (buffers a)) {m : Bytes} (h : Ledger a s 51 m) :
    ∃ t, Steps (buffers a).entry (inFlightTrace (buffers a)) s t ∧
      Ledger a t (if inFlight (arena a a.initial) (req a) then 60 else 85) m := by
  let p := buffers a
  have image := h.image e
  have bit : (s.regs.r13 &&& 67108864 != 0) = inFlight (arena a a.initial) (req a) := by
    rw [h.detail]
    exact inFlight_test _ _
  have code := canonical_code e
  let u := scalar p.entry s 51
  let t := scalar p.entry u 58
  have path := scalarStep (s := s) 51 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (by intro h; contradiction)
    (scalarStep (s := u) 58 (by decide) image rfl h.running code
      targets.space targets.ack targets.loss (by intro h; contradiction) (.stop t))
  have z : (!u.flags.zf) = inFlight (arena a a.initial) (req a) := by
    rw [← bit]
    change (!(Flags.logic .d (s.regs.r13 &&& 67108864) s.undefBit.1 s.flags).zf) = _
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,bne,BitVec.and_assoc]
  refine ⟨t,path,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,h.ack,h.detail,h.view⟩
  change addr p.entry (if u.flags.zf then 85 else 60) = _
  rw [← z]
  cases u.flags.zf <;> rfl


def elicitingTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 85,7,[]⟩,⟨addr p.entry 92,2,[]⟩]

theorem eliciting_run (e : Loaded l a) (targets : Targets (buffers a)) {m : Bytes} (h : Ledger a s 85 m) :
    ∃ t, Steps (buffers a).entry (elicitingTrace (buffers a)) s t ∧
      Ledger a t (if eliciting (arena a a.initial) (req a) then 94 else 156) m := by
  let p := buffers a
  have image := h.image e
  have bit : (s.regs.r13 &&& 33554432 != 0) = eliciting (arena a a.initial) (req a) := by
    rw [h.detail]
    exact eliciting_test _ _
  have code := canonical_code e
  let u := scalar p.entry s 85
  let t := scalar p.entry u 92
  have path := scalarStep (s := s) 85 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (by intro h; contradiction)
    (scalarStep (s := u) 92 (by decide) image rfl h.running code
      targets.space targets.ack targets.loss (by intro h; contradiction) (.stop t))
  have z : (!u.flags.zf) = eliciting (arena a a.initial) (req a) := by
    rw [← bit]
    change (!(Flags.logic .d (s.regs.r13 &&& 33554432) s.undefBit.1 s.flags).zf) = _
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,bne,BitVec.and_assoc]
  refine ⟨t,path,⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,h.ack,h.detail,h.view⟩
  change addr p.entry (if u.flags.zf then 156 else 94) = _
  rw [← z]
  cases u.flags.zf <;> rfl

end Quic.RecordGone.X86_64