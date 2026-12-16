import Proofs.QuicRefAckedARM64Compare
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



private theorem ne_landing (z : State) (b : Address) (v : UInt8)
    (pc : z.pc = b + 48) (eq : ConditionHolds .NE z.pstate = decide (v ≠ 7)) :
    scalar z 12 = z.setPC (b + (if v = 7 then 52 else 136)) := by
  change (program 0).evalInst (.bCond .NE 88) z = _
  simp only [Program.evalInst,execInstWithSvc,eq]
  by_cases q : v = 7 <;> simp [State.advancePC,State.setPC,pc,q,BitVec.add_assoc]

private theorem ne_compare (s : State) (v : UInt8) (arg : reg s 9 = v.toBitVec.setWidth 64) :
    ConditionHolds .NE (scalar s 11).pstate = decide (v ≠ 7) := by
  have cmpState : scalar s 11 = (s.setPState (AddWithCarry32 ((reg s 9).setWidth 32) (~~~7#32) true).2).advancePC := by
    change (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (x 9) 7 false) s = _
    simp [Program.evalInst,execInstWithSvc,evalAddSub,execAddSubImm,State.readReg,
      State.readReg32,State.writeReg,State.writeReg64,reg,Quic.HeapFree.ARM64.reg,x]
  rw [cmpState,arg]
  exact compare7 v

private theorem after_compare (h : Gate a s) (target : Address) :
    Gate a ((scalar s 11).setPC target) ∧ ((scalar s 11).setPC target).pc = target :=
  ⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.state,h.arg,h.base,h.refPtr,h.stack⟩,rfl⟩

theorem route_tail (e : Loaded l a) (h : Gate a s)
    (pc : s.pc = (buffers a).entry + 44) (arg : reg s 9 = (tag a).toBitVec.setWidth 64) :
    ∃ t, Steps (buffers a).entry [⟨(buffers a).entry + 44,4,[]⟩,⟨(buffers a).entry + 48,4,[]⟩] s t ∧
      Gate a t ∧ t.pc = (buffers a).entry + (if tag a = 7 then 52 else 136) := by
  let p := buffers a
  have image := h.image e
  let z := scalar s 11
  let t := scalar z 12
  have pc11 : z.pc = p.entry + 48 := by
    change s.pc + 4 = _
    rw [pc]
    rw [BitVec.add_assoc]; rfl
  have step2 := scalarStep (s := s) ⟨11,by decide⟩ image h.running pc trivial
    (scalarStep (s := z) ⟨12,by decide⟩ image h.running pc11 trivial (.stop t))
  refine ⟨t,step2,?_⟩
  have landing : t = z.setPC (p.entry + (if tag a = 7 then 52 else 136)) :=
    ne_landing z p.entry (tag a) pc11 (ne_compare s (tag a) arg)
  rw [landing]
  exact after_compare h _

def routeTrace (p : Buffers) (k : UInt8) : List Event :=
  [⟨p.entry + 36,4,[]⟩,⟨p.entry + 40,4,[]⟩] ++
    if k = 2 then [] else [⟨p.entry + 44,4,[]⟩,⟨p.entry + 48,4,[]⟩]

theorem route_run (e : Loaded l a) (h : Tagged a s) :
    ∃ t, Steps (buffers a).entry (routeTrace (buffers a) (tag a)) s t ∧
      Gate a t ∧ t.pc = (buffers a).entry + (if tag a = 2 ∨ tag a = 7 then 52 else 136) := by
  let p := buffers a
  let u := scalar s 9
  let v := scalar u 10
  have image := h.image e
  have pc9 : u.pc = p.entry + 40 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc]; rfl
  have cmp : ConditionHolds .EQ u.pstate = decide (tag a = 2) := by
    have cmpState : u = (s.setPState (AddWithCarry32 ((reg s 9).setWidth 32) (~~~2#32) true).2).advancePC := by
      change (program 0).evalInst (.addSubImm .W32 .SUBS .xzr (x 9) 2 false) s = _
      simp [Program.evalInst,execInstWithSvc,evalAddSub,execAddSubImm,State.readReg,
        State.readReg32,State.writeReg,State.writeReg64,reg,Quic.HeapFree.ARM64.reg,x]
    have value : reg s 9 = (tag a).toBitVec.setWidth 64 := h.value
    rw [cmpState,value]
    exact compare2 _
  have step := scalarStep (s := s) ⟨9,by decide⟩ image h.running h.pc trivial
    (scalarStep (s := u) ⟨10,by decide⟩ image h.running pc9 trivial (.stop v))
  have branch : v = u.setPC (p.entry + (if tag a = 2 then 52 else 44)) := by
    change (program 0).evalInst (.bCond .EQ 12) u = _
    simp only [Program.evalInst,execInstWithSvc,cmp]
    by_cases q : tag a = 2 <;> simp [State.advancePC,State.setPC,pc9,q,BitVec.add_assoc]
  rw [branch] at step
  by_cases two : tag a = 2
  · simp only [if_pos two] at step
    refine ⟨u.setPC (p.entry + 52),by rw [routeTrace,if_pos two,List.append_nil]; exact step,
      ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.state,h.arg,h.base,h.refPtr,h.stack⟩,?_⟩
    rw [if_pos (Or.inl two)]; rfl
  simp only [if_neg two] at step
  let w := u.setPC (p.entry + 44)
  have g : Gate a w := ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,h.state,h.arg,h.base,h.refPtr,h.stack⟩
  obtain ⟨t,path,gate,pc⟩ := route_tail e g rfl h.value
  refine ⟨t,by rw [routeTrace,if_neg two]; exact step.append path,gate,?_⟩
  simpa only [two,false_or] using pc

end Quic.RefAcked.ARM64
