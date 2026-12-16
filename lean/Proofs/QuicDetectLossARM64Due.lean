import Proofs.QuicDetectLossDeadlineRule
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64Decision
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

def dueTrace (p : Buffers) : List Event := [⟨p.entry+336,4,[]⟩,⟨p.entry+340,4,[]⟩]

theorem due_run (e : Loaded l a) (h : Visiting a s i item 336)
    (time : reg s 11 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (dueTrace (buffers a)) s t ∧
      Visiting a t i item (if (candidateW a.input item).toNat < (packetTimeW a.input item).toNat then 220 else 344) ∧
      reg t 11 = candidateW a.input item := by
  let p := buffers a
  let flags := (AddWithCarry64 (reg s 11) (reg s 22) false).2
  let u := ((s.writeReg64 (.gpr 11) (reg s 11 + reg s 22)).setPState flags).advancePC
  have step : scalar s 84 = u := by
    change (program 0).evalInst (.addSubShift .W64 .ADDS (.gpr 11) (.gpr 11) (.gpr 22) .LSL 0) s = _
    simp [u,flags,Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,reg,HeapFree.ARM64.reg,
      State.readReg,State.writeReg,noCarryAdd,State.writeReg64,State.advancePC,State.setPC,State.setPState]
  have sum : reg u 11 = candidateW a.input item := by
    change reg s 11 + reg s 22 = _
    rw [time,h.delay];rfl
  have carry : u.pstate.c = decide ((candidateW a.input item).toNat < (packetTimeW a.input item).toNat) := by
    apply Bool.eq_iff_iff.mpr
    rw [show u.pstate.c = _ from additionCarry (reg s 11) (reg s 22),time,h.delay,
      decide_eq_true_eq,decide_eq_true_eq]
    exact (wrapped _ _).symm
  have pcu : u.pc = p.entry + 340 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have path : Steps p.entry (dueTrace p) s (scalar u 85) := by
    apply scalarStep (s := s) ⟨84,by decide⟩ (h.toControl.image e) h.running h.pc trivial
    change Steps p.entry [observe p.entry 85 (scalar s 84)] (scalar s 84) _
    rw [step]
    exact scalarStep (s := u) ⟨85,by decide⟩ (h.toControl.image e) h.running pcu trivial (.stop _)
  have branch : scalar u 85 =
      if (candidateW a.input item).toNat < (packetTimeW a.input item).toNat
      then u.setPC (u.pc+(-120)) else u.advancePC := by
    change (program 0).evalInst (.bCond .CS (-120)) u = _
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,carry]
  have fixed : Fixed a u := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n11 : j ≠ 11#5 := fun hj => (by decide : ¬18 ≤ (11#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 11 _).read j = _
    simp [RegFile.read,RegFile.write,n11]

  have hu : Visiting a u i item 340 := ⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pcu,h.atSlot,h.progress,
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
  rw [branch] at path
  by_cases over : (candidateW a.input item).toNat < (packetTimeW a.input item).toNat
  · rw [if_pos over] at path ⊢
    have eq : u.setPC (u.pc+(-120)) =
        {u with pc := p.entry+220} := by
      unfold State.setPC
      rw [pcu,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,hu.flags u.pstate _,sum⟩
  · rw [if_neg over] at path ⊢
    have eq : u.advancePC =
        {u with pc := p.entry+344} := by
      unfold State.advancePC
      rw [pcu,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,hu.flags u.pstate _,sum⟩

end Quic.DetectLoss.Machine.ARM64
