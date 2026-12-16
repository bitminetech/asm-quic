import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64ReadInfo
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

theorem Visiting.flags (h : Visiting a s i item off) (v : PState) (next : Nat) :
    Visiting a {s with pstate := v, pc := (buffers a).entry + BitVec.ofNat 64 next} i item next :=
  ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.atSlot,h.progress,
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
    h.record⟩

def liveTestTrace (p : Buffers) : List Event := [⟨p.entry+272,4,[]⟩,⟨p.entry+276,4,[]⟩]

theorem liveTest_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (h : Visiting a s i item 272) (info : reg s 9 = infoW a.input item) :
    ∃ t, Steps (buffers a).entry (liveTestTrace (buffers a)) s t ∧
      Visiting a t i item (if item.live = none then 220 else 280) ∧ reg t 9 = infoW a.input item := by
  let p := buffers a
  have dead := info_dead a.input valid h.atSlot
  let u : State := {s with pc := s.pc+4,pstate := (scalar s 68).pstate}
  have op : scalar s 68 = u := rfl
  have pcu : u.pc = p.entry+276 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have zero : u.pstate.z = (reg s 9 &&& 0x1000000 == 0) := by
    change ((program 0).evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 9) 0x1000000) s).pstate.z = _
    simp [Program.evalInst,execInstWithSvc,evalLogical,State.readReg,State.writeReg,
      State.readReg64,State.setPState,State.setPC,State.advancePC,reg,HeapFree.ARM64.reg]
  have branch : scalar u 69 =
      if item.live = none then u.setPC (u.pc+(-56)) else u.advancePC := by
    change (if u.pstate.z then u.setPC (u.pc+(-56)) else u.advancePC) = _
    simp only [zero,beq_iff_eq,info,dead]
  have image := h.toControl.image e
  have path : Steps p.entry (liveTestTrace p) s (scalar u 69) := by
    apply scalarStep (s := s) ⟨68,by decide⟩ image h.running h.pc trivial
    change Steps p.entry [observe p.entry 69 u] (scalar s 68) _
    rw [op]
    exact scalarStep (s := u) ⟨69,by decide⟩ image h.running pcu trivial (.stop _)
  rw [branch] at path
  let next := if item.live = none then 220 else 280
  let t : State := {s with pstate := u.pstate, pc := p.entry + BitVec.ofNat 64 next}
  have eq : (if item.live = none then u.setPC (u.pc+(-56)) else u.advancePC) = t := by
    unfold t next
    by_cases unused : item.live = none
    · rw [if_pos unused,if_pos unused]
      unfold State.setPC
      rw [pcu,BitVec.add_assoc];rfl
    · rw [if_neg unused,if_neg unused]
      unfold State.advancePC
      rw [pcu,BitVec.add_assoc];rfl
  rw [eq] at path
  exact ⟨t,path,h.flags u.pstate next,info⟩

end Quic.DetectLoss.Machine.ARM64
