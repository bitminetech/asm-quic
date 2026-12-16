import Proofs.QuicRefAckedARM64Miss
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



theorem isReset (v : UInt8) :
    ConditionHolds .EQ
      (AddWithCarry32 ((v.toBitVec.setWidth 64).setWidth 32) (~~~7#32) true).2 =
      decide (v = 7) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

private theorem reset_landing (z : State) (b : Address) (v : UInt8)
    (pc : z.pc = b + 76) (eq : ConditionHolds .EQ z.pstate = decide (v = 7)) :
    scalar z 19 = z.setPC (b + (if v = 7 then 124 else 80)) := by
  change (program 0).evalInst (.bCond .EQ 48) z = _
  simp only [Program.evalInst,execInstWithSvc,eq]
  by_cases q : v = 7 <;> simp [State.advancePC,State.setPC,pc,q,BitVec.add_assoc]

private theorem reset_compare (s : State) (v : UInt8) (arg : reg s 9 = v.toBitVec.setWidth 64) :
    ConditionHolds .EQ (scalar s 18).pstate = decide (v = 7) := by
  have cmpState : scalar s 18 = (s.setPState (AddWithCarry32 ((reg s 9).setWidth 32) (~~~7#32) true).2).advancePC := by
    change (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (x 9) 7 false) s = _
    simp [Program.evalInst,execInstWithSvc,evalAddSub,execAddSubImm,State.readReg,
      State.readReg32,State.writeReg,State.writeReg64,reg,Quic.HeapFree.ARM64.reg,x]
  rw [cmpState,arg]
  exact isReset v


def liveTrace (p : Buffers) (ref : Address) : List Event :=
  [⟨p.entry+68,4,[(.read,ref,1)]⟩,⟨p.entry+72,4,[]⟩,⟨p.entry+76,4,[]⟩]

private theorem afterCompare (h : Selected a s) (target : Address) :
    Selected a ((scalar s 18).setPC target) :=
  ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.base,h.refPtr,h.stack,h.result,h.first⟩

private theorem choose (e : Loaded l a) (h : Selected a s)
    (pc : s.pc = (buffers a).entry + 72) (arg : reg s 9 = (tag a).toBitVec.setWidth 64) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry + 72,4,[]⟩,⟨(buffers a).entry + 76,4,[]⟩] s t ∧
      Selected a t ∧ AtSite a t (if tag a = 7 then 124 else 80) := by
  let p := buffers a
  let v := scalar s 18
  let t := scalar v 19
  have pcv : v.pc = p.entry + 76 := by
    change s.pc+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have image := h.image e
  have path := scalarStep (s := s) ⟨18,by decide⟩ image h.running pc trivial
    (scalarStep (s := v) ⟨19,by decide⟩ image h.running pcv trivial (.stop t))
  refine ⟨t,path,?_⟩
  have endpc : t = v.setPC (p.entry + (if tag a = 7 then 124 else 80)) :=
    reset_landing v p.entry (tag a) pcv (reset_compare s (tag a) arg)
  rw [endpc]
  refine ⟨afterCompare h _,?_⟩
  change p.entry + (if tag a = 7 then 124 else 80) = p.entry + BitVec.ofNat 64 (if tag a = 7 then 124 else 80)
  split <;> rfl

theorem live_run (e : Loaded l a) (h : Selected a s)
    (pc : AtSite a s 68) :
    ∃ t, Steps (buffers a).entry (liveTrace (buffers a) (frameRef a)) s t ∧ Selected a t ∧
      AtSite a t (if tag a = 7 then 124 else 80) := by
  let p := buffers a
  let u := scalar s 17
  have loc : s.pc = p.entry + 68 := pc
  have grant : Grant s 17 := by
    change s.mem.canRead (reg s 20) 1 = true
    rw [h.refPtr]
    exact h.stack.readable _ _ (e.readable _ _ (.inl (by simpa using ref_scope e 0 1 (by decide) (by decide))))
  have pcu : u.pc = p.entry + 72 := by
    change s.pc+4 = _
    rw [loc,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨17,by decide⟩ (h.image e) h.running loc grant (.stop u)
  have value : reg u 9 = (tag a).toBitVec.setWidth 64 := by
    change (s.mem.read8 (reg s 20)).setWidth 64 = _
    rw [h.refPtr,tag_read e h.stack]
  have fixed : Fixed a u := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n9 : j ≠ 9#5 := by intro hj;subst j;exact (by decide : ¬ 18 ≤ (9#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change (s.regs.write 9 ((s.mem.read8 (reg s 20)).setWidth 64)).read j = _
    simp [RegFile.read,RegFile.write,n9]
  have hu : Selected a u :=
    ⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,h.base,h.refPtr,h.stack,h.result,h.first⟩
  obtain ⟨t,tail,endState,landing⟩ := choose e hu pcu value
  exact ⟨t,by simpa only [liveTrace,observe,h.refPtr,List.cons_append,List.nil_append] using path.append tail,
    endState,landing⟩

end Quic.RefAcked.ARM64
