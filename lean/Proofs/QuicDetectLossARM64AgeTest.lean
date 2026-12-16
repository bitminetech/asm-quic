import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64SentinelTest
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

open Quic.RangesRemove.ARM64 (compareFlags compareCarry)
open Quic.StreamAdvance.ARM64 (zeroFlag)

def ageTestTrace (p : Buffers) : List Event := [⟨p.entry+328,4,[]⟩,⟨p.entry+332,4,[]⟩]

theorem ageTest_run (e : Loaded l a) (h : Visiting a s i item 328)
    (info : reg s 9 = infoW a.input item) (pn : reg s 10 = packetNumberW a.input item) (time : reg s 11 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (ageTestTrace (buffers a)) s t ∧
      Visiting a t i item (if (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat then 364 else 336) ∧
      reg t 9 = infoW a.input item ∧
      reg t 10 = packetNumberW a.input item ∧
      reg t 11 = packetTimeW a.input item := by
  let p := buffers a
  let u := (s.setPState (compareFlags (reg s 11) (reg s 23))).advancePC
  have cmp : scalar s 82 = u := by
    change (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 23) .LSL 0) s = _
    simp [u,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have pcu : u.pc = p.entry + 332 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have image := h.toControl.image e
  have path : Steps p.entry (ageTestTrace p) s (scalar u 83) := by
    apply scalarStep (s := s) ⟨82,by decide⟩ image h.running h.pc trivial
    change Steps p.entry [observe p.entry 83 (scalar s 82)] (scalar s 82) _
    rw [cmp]
    exact scalarStep (s := u) ⟨83,by decide⟩ image h.running pcu trivial (.stop _)
  have branch : scalar u 83 =
      if (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat then u.setPC (u.pc+32) else u.advancePC := by
    change (if ConditionHolds .LS u.pstate then u.setPC (u.pc+32) else u.advancePC) = _
    have flag : ConditionHolds .LS u.pstate = true ↔
        (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat := by
      have flags : u.pstate = compareFlags (reg s 11) (reg s 23) := rfl
      rw [flags,time,h.cutoff]
      simp only [ConditionHolds,compareCarry,zeroFlag]
      simp;omega
    simp only [flag]
  rw [branch] at path
  by_cases test : (packetTimeW a.input item).toNat ≤ (cutoffW a.input.x).toNat
  · rw [if_pos test] at path ⊢
    have eq : u.setPC (u.pc+32) =
        {s with pstate := u.pstate,pc := p.entry+364} := by
      unfold State.setPC
      rw [pcu,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,h.flags u.pstate _,info,pn,time⟩
  · rw [if_neg test] at path ⊢
    have eq : u.advancePC =
        {s with pstate := u.pstate,pc := p.entry+336} := by
      unfold State.advancePC
      rw [pcu,BitVec.add_assoc];rfl
    rw [eq] at path
    exact ⟨_,path,h.flags u.pstate _,info,pn,time⟩

end Quic.DetectLoss.Machine.ARM64
