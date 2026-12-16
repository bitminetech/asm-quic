import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64Scanning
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

open Quic.RangesRemove.ARM64 (compareFlags)

def scanTestTrace (p : Buffers) (c : Address) : List Event :=
  [⟨p.entry+220,4,[(.read,c+2216,8)]⟩,⟨p.entry+224,4,[]⟩,⟨p.entry+228,4,[]⟩]

theorem scanTest_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {i : Nat} (h : Scanning a s i 220) :
    ∃ t, Steps (buffers a).entry (scanTestTrace (buffers a) (connection a)) s t ∧
      Scanning a t i (if a.input.x.occupied.length ≤ i then 540 else 232) := by
  let p := buffers a
  have f : Field p (connection a+2216) (a.input.c+2216) :=
    a.input.connField 2216 (by decide) (by decide)
  have same : View (buffers a) (arena a s) (arena a s) := fun _ _ => rfl
  have fits := a.input.indexFits valid h.bound
  let u := scalar s 55
  let v := (u.setPState (compareFlags (reg u 24) (reg u 9))).advancePC
  have image := h.toControl.image e
  have rd : Grant s 55 := by
    change s.mem.canRead (reg s 19+2216) 8 = true
    rw [h.connPtr];exact h.writes.readable _ _ (e.readable _ _ (.inl (f.area e.geometry)))
  have cmp : scalar u 56 = v := by
    change (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 24) (.gpr 9) .LSL 0) u = _
    simp [v,reg,HeapFree.ARM64.reg,Program.evalInst,execInstWithSvc,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,compareFlags,State.writeReg64]
  have pcu : u.pc = p.entry + 224 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 228 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have path : Steps p.entry (scanTestTrace p (connection a)) s (scalar v 57) := by
    have tail : Steps p.entry [observe p.entry 56 u,observe p.entry 57 v] u (scalar v 57) := by
      apply scalarStep (s := u) ⟨56,by decide⟩ image h.running pcu trivial
      change Steps p.entry [observe p.entry 57 v] (scalar u 56) _
      rw [cmp]
      exact scalarStep (s := v) ⟨57,by decide⟩ image h.running pcv trivial (.stop _)
    have run := scalarStep (s := s) ⟨55,by decide⟩ image h.running h.pc rd tail
    simpa only [scanTestTrace,observe,h.connPtr] using run
  have num : (reg u 9).toNat = a.input.x.occupied.length := by
    change (s.mem.read64 (reg s 19+2216)).toNat = _
    rw [h.connPtr,prior_word same e f];exact h.count valid
  have flag : v.pstate.c = decide (a.input.x.occupied.length ≤ i) := by
    have val : reg u 24 = BitVec.ofNat 64 i := h.cursor
    change (AddWithCarry64 (reg u 24) (~~~(reg u 9)) true).2.c = _
    rw [comparisonCarry,num,val,fits]
  have branch : scalar v 57 =
      if a.input.x.occupied.length ≤ i then v.setPC (v.pc+312) else v.advancePC := by
    change (program 0).evalInst (.bCond .CS 312) v = _
    simp [Program.evalInst,execInstWithSvc,ConditionHolds,flag]
  have fixed : Fixed a v := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := fun hj => (by decide : ¬18 ≤ (9#5).toNat) (hj ▸ hi)
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change (s.regs.write 9 _).read j = _
    simp [RegFile.read,RegFile.write,n9]

  rw [branch] at path
  by_cases done : a.input.x.occupied.length ≤ i
  · rw [if_pos done] at path ⊢
    refine ⟨_,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,?_,h.bound,h.progress,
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
    h.remaining⟩⟩
    change v.pc+312 = _
    rw [pcv,BitVec.add_assoc];rfl
  · rw [if_neg done] at path ⊢
    refine ⟨_,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,?_,h.bound,h.progress,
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
    h.remaining⟩⟩
    change v.pc+4 = _
    rw [pcv,BitVec.add_assoc];rfl

end Quic.DetectLoss.Machine.ARM64
