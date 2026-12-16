import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64NoBarrier
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

open Quic.RangesRemove.ARM64 (compareFlags)
open Quic.StreamAdvance.ARM64 (zeroFlag)

def sameEndpointTrace (p : Buffers) : List Event := [⟨p.entry+472,4,[]⟩,⟨p.entry+476,4,[]⟩]

theorem sameEndpoint_run (e : Loaded l a) (h : Tracking a s i item 472 q)
    (time : reg s 11 = packetTimeW a.input item) (ack : reg s 12 = bar) (word : reg s 9 = lastW q.2) :
    ∃ t, Steps (buffers a).entry (sameEndpointTrace (buffers a)) s t ∧
      Tracking a t i item (if bar = lastW q.2 then 484 else 480) q ∧
      reg t 11 = packetTimeW a.input item ∧ reg t 12 = bar ∧ reg t 9 = lastW q.2 := by
  let p := buffers a
  let u := (s.setPState (compareFlags (reg s 12) (reg s 9))).advancePC
  have cmp : scalar s 118 = u := by
    change (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 9) .LSL 0) s = _
    simp [u,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have pcu : u.pc = p.entry + 476 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have image := h.toControl.image e
  have path : Steps p.entry (sameEndpointTrace p) s (scalar u 119) := by
    apply scalarStep (s := s) ⟨118,by decide⟩ image h.running h.pc trivial
    change Steps p.entry [observe p.entry 119 (scalar s 118)] (scalar s 118) _
    rw [cmp]
    exact scalarStep (s := u) ⟨119,by decide⟩ image h.running pcu trivial (.stop _)
  have branch : scalar u 119 =
      if bar = lastW q.2 then u.setPC (u.pc+8) else u.advancePC := by
    change (if u.pstate.z then u.setPC (u.pc+8) else u.advancePC) = _
    have test : u.pstate.z = true ↔ bar = lastW q.2 := by
      change (compareFlags (reg s 12) (reg s 9)).z = true ↔ _
      rw [zeroFlag,ack,word,decide_eq_true_eq]
      exact ⟨BitVec.eq_of_toNat_eq,congrArg BitVec.toNat⟩
    simp only [test]
  rw [branch] at path
  by_cases check : bar = lastW q.2
  · rw [if_pos check] at path ⊢
    have pc : (u.setPC (u.pc+8)).pc = p.entry+484 := by
      change u.pc+8 = _
      rw [pcu,BitVec.add_assoc];rfl
    exact ⟨_,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,pc,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    h.record⟩,time,ack,word⟩
  · rw [if_neg check] at path ⊢
    have pc : u.advancePC.pc = p.entry+480 := by
      change u.pc+4 = _
      rw [pcu,BitVec.add_assoc];rfl
    exact ⟨_,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,pc,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    h.record⟩,time,ack,word⟩

end Quic.DetectLoss.Machine.ARM64
