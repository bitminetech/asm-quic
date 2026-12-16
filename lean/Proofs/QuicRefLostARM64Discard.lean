import Proofs.QuicRefLostARM64Resolve
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




def discardTrace (p : Buffers) (v : Address) : List Event :=
  [⟨p.entry+80,4,[(.read,v,8)]⟩,⟨p.entry+84,4,[]⟩,⟨p.entry+88,4,[]⟩]

private theorem testDiscard (s : State) :
    ConditionHolds .NE (scalar s 21).pstate = (reg s 9).getLsbD 2 := by
  change (!decide (reg s 9 &&& 4 = 0)) = _
  rw [masked_discard]
  cases (reg s 9).getLsbD 2 <;> decide

private theorem jumpDiscard (b : Address) (v : State) (pc : v.pc = b+88) (flag : Bool)
    (test : ConditionHolds .NE v.pstate = flag) :
    scalar v 22 = v.setPC (b + BitVec.ofNat 64 (if flag then 308 else 92)) := by
  change (program 0).evalInst (.bCond .NE 220) v = _
  simp only [Program.evalInst,execInstWithSvc,test]
  cases flag <;> simp [State.advancePC,State.setPC,pc,BitVec.add_assoc]

theorem discard_run (e : Loaded l a) (h : Crypto a s)
    (pc : AtSite a s 80) :
    ∃ t, Steps (buffers a).entry (discardTrace (buffers a) (spacePtr a)) s t ∧ Crypto a t ∧
      AtSite a t (if discarded a then 308 else 92) := by
  let p := buffers a
  let u := scalar s 20
  let v := scalar u 21
  have loc : s.pc = p.entry + 80 := pc
  have pu : u.pc = p.entry + 84 := by
    change s.pc + 4 = _
    rw [loc,BitVec.add_assoc];rfl
  have pv : v.pc = p.entry + 88 := by
    change u.pc + 4 = _
    rw [pu,BitVec.add_assoc];rfl
  have grant : Grant s 20 := by
    change s.mem.canRead (reg s 0) 8 = true
    rw [h.ptr]
    exact h.stack.readable _ _ (e.readable _ _ (.inl ((flags_field a).area e.geometry)))
  have path := scalarStep (s := s) ⟨20,by decide⟩ (h.image e) h.running loc grant
    (scalarStep (s := u) ⟨21,by decide⟩ (h.image e) h.running pu trivial
      (scalarStep (s := v) ⟨22,by decide⟩ (h.image e) h.running pv trivial (.stop (scalar v 22))))
  have data : reg u 9 = flagsWord a := by
    change s.mem.read64 (reg s 0) = _
    rw [h.ptr,h.flags e]
  have test : ConditionHolds .NE v.pstate = discarded a := by
    rw [testDiscard,data];rfl
  rw [jumpDiscard _ _ pv _ test] at path
  refine ⟨v.setPC (p.entry + BitVec.ofNat 64 (if discarded a then 308 else 92)),by simpa only [discardTrace,observe,h.ptr] using path,
    ⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,h.refPtr,h.stack,h.ptr⟩,rfl⟩
  refine ⟨h.fixed.1,?_⟩
  intro j hi n19 n20 n21 n22 n23 n24 n29 n30
  have n9 : j ≠ 9#5 := by intro hj;subst j;contradiction
  rw [← h.fixed.2 _ hi n19 n20 n21 n22 n23 n24 n29 n30]
  change (s.regs.write 9 (s.mem.read64 (reg s 0))).read j = _
  simp [RegFile.read,RegFile.write,n9]

end Quic.RefLost.ARM64
