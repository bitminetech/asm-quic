import Proofs.QuicDetectLossEligibility
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64DeadSlot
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
open Quic.StreamAdvance.ARM64 (zeroFlag)

def spaceTestTrace (p : Buffers) : List Event :=
  [⟨p.entry+280,4,[]⟩,⟨p.entry+284,4,[]⟩,⟨p.entry+288,4,[]⟩]

theorem spaceTest_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) (h : Visiting a s i item 280) (info : reg s 9 = infoW a.input item) :
    ∃ t, Steps (buffers a).entry (spaceTestTrace (buffers a)) s t ∧
      Visiting a t i item (if pkt.space ≠ a.input.x.space then 220 else 292) ∧ reg t 9 = infoW a.input item := by
  let p := buffers a
  have field := (a.input.packetValues valid h.atSlot live).1
  have target : (space a).toNat = a.input.x.space := a.input.space_nat
  have same : spaceBits (infoW a.input item) = space a ↔ pkt.space = a.input.x.space := by
    rw [← field,← target];exact ⟨fun h => congrArg BitVec.toNat h,BitVec.eq_of_toNat_eq⟩
  let bits := spaceBits (reg s 9)
  let u : State := {s with regs := s.regs.write 10 bits,pc := s.pc+4}
  let v := (u.setPState (compareFlags bits (reg s 20))).advancePC
  have image := h.toControl.image e
  have unpack : scalar s 70 = u := by
    change (s.writeReg64 (.gpr 10) (evalBitfield .W64 .UBFM (reg s 10) (reg s 9) 16 23)).advancePC = _
    have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
    have shift : evalBitfield .W64 .UBFM (reg s 10) (reg s 9) 16 23 = bits := by
      simp [evalBitfield,eq,bits,spaceBits,show BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = 255#64 by decide]
    rw [shift];rfl
  have cmp : scalar u 71 = v := by
    change (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 20) .LSL 0) u = _
    change _ = (u.setPState (compareFlags (reg u 10) (reg u 20))).advancePC
    simp [reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have pcu : u.pc = p.entry + 284 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 288 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path : Steps p.entry (spaceTestTrace p) s (scalar v 72) := by
    apply scalarStep (s := s) ⟨70,by decide⟩ image h.running h.pc trivial
    change Steps p.entry [observe p.entry 71 u,observe p.entry 72 v] (scalar s 70) _
    rw [unpack]
    apply scalarStep (s := u) ⟨71,by decide⟩ image h.running pcu trivial
    change Steps p.entry [observe p.entry 72 v] (scalar u 71) _
    rw [cmp]
    exact scalarStep (s := v) ⟨72,by decide⟩ image h.running pcv trivial (.stop _)
  have test : v.pstate.z = decide (pkt.space = a.input.x.space) := by
    change (compareFlags (spaceBits (reg s 9)) (reg s 20)).z = _
    rw [zeroFlag,info,h.index,field,target]
  have branch : scalar v 72 =
      if pkt.space ≠ a.input.x.space then v.setPC (v.pc+(-68)) else v.advancePC := by
    change (if !v.pstate.z then v.setPC (v.pc+(-68)) else v.advancePC) = _
    simp [test]
  have fixed : Fixed a u := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n10 : j ≠ 10#5 := fun hj => (by decide : ¬18 ≤ (10#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 10 _).read j = _
    simp [RegFile.read,RegFile.write,n10]

  have hu : Visiting a u i item 284 := ⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pcu,h.atSlot,h.progress,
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
  by_cases other : pkt.space ≠ a.input.x.space
  · rw [if_pos other] at path ⊢
    have eq : v.setPC (v.pc+(-68)) =
        {u with pstate := v.pstate,pc := p.entry+220} := by
      unfold State.setPC
      rw [pcv,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,hu.flags v.pstate _,info⟩
  · rw [if_neg other] at path ⊢
    have eq : v.advancePC =
        {u with pstate := v.pstate,pc := p.entry+292} := by
      unfold State.advancePC
      rw [pcv,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,hu.flags v.pstate _,info⟩

end Quic.DetectLoss.Machine.ARM64
