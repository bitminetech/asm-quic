import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64Selection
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

open Quic.RangesRemove.ARM64 (compareFlags)

def gapTestTrace (p : Buffers) : List Event := [⟨p.entry+308,4,[]⟩,⟨p.entry+312,4,[]⟩,⟨p.entry+316,4,[]⟩]

theorem gapTest_run (e : Loaded l a) (h : Visiting a s i item 308)
    (info : reg s 9 = infoW a.input item) (pn : reg s 10 = packetNumberW a.input item) (time : reg s 11 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (gapTestTrace (buffers a)) s t ∧
      Visiting a t i item (if 3 ≤ (largest a - packetNumberW a.input item).toNat then 364 else 320) ∧
      reg t 9 = infoW a.input item ∧
      reg t 10 = packetNumberW a.input item ∧
      reg t 11 = packetTimeW a.input item := by
  let p := buffers a
  let u := scalar s 77
  let v := (u.setPState (compareFlags (reg u 12) 3)).advancePC
  have cmp : scalar u 78 = v := by
    change (program 0).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 12) 3 false) u = _
    simp [v,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      execAddSubImm,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have pcu : u.pc = p.entry + 312 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 316 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have image := h.toControl.image e
  have path : Steps p.entry (gapTestTrace p) s (scalar v 79) := by
    apply scalarStep (s := s) ⟨77,by decide⟩ image h.running h.pc trivial
    apply scalarStep (s := u) ⟨78,by decide⟩ image h.running pcu trivial
    change Steps p.entry [observe p.entry 79 (scalar u 78)] (scalar u 78) _
    rw [cmp]
    exact scalarStep (s := v) ⟨79,by decide⟩ image h.running pcv trivial (.stop _)
  have branch : scalar v 79 =
      if 3 ≤ (largest a - packetNumberW a.input item).toNat then v.setPC (v.pc+48) else v.advancePC := by
    have flag : v.pstate.c = decide (3 ≤ (largest a - packetNumberW a.input item).toNat) := by
      change (AddWithCarry64 (reg s 25 - reg s 10) (~~~(3#64)) true).2.c = _
      rw [comparisonCarry,h.number,pn];rfl
    change (program 0).evalInst (.bCond .CS 48) v = _
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flag]
  have fixed : Fixed a u := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n12 : j ≠ 12#5 := fun hj => (by decide : ¬18 ≤ (12#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 12 _).read j = _
    simp [RegFile.read,RegFile.write,n12]

  have hu : Visiting a u i item 312 := ⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pcu,h.atSlot,h.progress,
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
  by_cases test : 3 ≤ (largest a - packetNumberW a.input item).toNat
  · rw [if_pos test] at path ⊢
    have eq : v.setPC (v.pc+48) =
        {u with pstate := v.pstate,pc := p.entry+364} := by
      unfold State.setPC
      rw [pcv,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,hu.flags v.pstate _,info,pn,time⟩
  · rw [if_neg test] at path ⊢
    have eq : v.advancePC =
        {u with pstate := v.pstate,pc := p.entry+320} := by
      unfold State.advancePC
      rw [pcv,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,hu.flags v.pstate _,info,pn,time⟩

end Quic.DetectLoss.Machine.ARM64
