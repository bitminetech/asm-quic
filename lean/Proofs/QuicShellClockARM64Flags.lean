import Proofs.QuicShellClockARM64Native

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem extend32 (v : BitVec 32) :
    (v.setWidth 64 == 0#64) = (v == 0#32) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro eq
    have hz := congrArg (BitVec.setWidth 32) eq
    rw [BitVec.setWidth_setWidth_of_le _ (by decide)] at hz
    simpa using hz
  · intro eq;rw [eq];rfl

theorem test_macos_0_error {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.pc = plus p.entry 44)
    (status : (reg u 0 = 0#64)) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.monoTestPlan p .macosArm) t ∧
      Active .macos p s t ∧ t.pc = plus p.entry 108 ∧ t.mem = u.mem ∧ reg t 0 = reg u 0 := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 44 := atPC
  have ev0 : observe u (.cbz .W64 false (.gpr 0) 64) = ⟨plus p.entry 44,4,[]⟩ := by simp only [observe,pc0]
  have test0 : ((reg u 0 == 0#64)) = true := by
    change (reg u 0 == 0#64) = true
    simp at status ⊢;exact status
  let t1 : State := {u with pc := plus p.entry 108}
  have take0 : opb4000200 u = t1 := by
    unfold opb4000200
    rw [test0,pc0]
    simp [plus,BitVec.add_assoc,t1]
  have next0 : t1.pc = plus p.entry 108 := rfl
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 44 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨11,by decide⟩
      (.cbz .W64 false (.gpr 0) 64) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb4000200_eq _ u,take0]
    exact .nil _
  exact ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,next0,rfl,rfl⟩

theorem test_macos_0_success {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.pc = plus p.entry 44)
    (status : (reg u 0 ≠ 0#64)) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.monoTestPlan p .macosArm) t ∧
      Active .macos p s t ∧ t.pc = plus p.entry 48 ∧ t.mem = u.mem ∧ reg t 0 = reg u 0 := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 44 := atPC
  have ev0 : observe u (.cbz .W64 false (.gpr 0) 64) = ⟨plus p.entry 44,4,[]⟩ := by simp only [observe,pc0]
  have test0 : ((reg u 0 == 0#64)) = false := by
    change (reg u 0 == 0#64) = false
    simp at status ⊢;exact status
  let t1 : State := {u with pc := plus p.entry 48}
  have take0 : opb4000200 u = t1 := by
    unfold opb4000200
    rw [test0,pc0]
    simp [plus,BitVec.add_assoc,t1]
  have next0 : t1.pc = plus p.entry 48 := rfl
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 44 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨11,by decide⟩
      (.cbz .W64 false (.gpr 0) 64) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb4000200_eq _ u,take0]
    exact .nil _
  exact ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,next0,rfl,rfl⟩

theorem test_macos_1_error {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.pc = plus p.entry 68)
    (status : (reg u 0 = 0#64)) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.wallTestPlan p .macosArm) t ∧
      Active .macos p s t ∧ t.pc = plus p.entry 108 ∧ t.mem = u.mem ∧ reg t 0 = reg u 0 := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 68 := atPC
  have ev0 : observe u (.cbz .W64 false (.gpr 0) 40) = ⟨plus p.entry 68,4,[]⟩ := by simp only [observe,pc0]
  have test0 : ((reg u 0 == 0#64)) = true := by
    change (reg u 0 == 0#64) = true
    simp at status ⊢;exact status
  let t1 : State := {u with pc := plus p.entry 108}
  have take0 : opb4000140 u = t1 := by
    unfold opb4000140
    rw [test0,pc0]
    simp [plus,BitVec.add_assoc,t1]
  have next0 : t1.pc = plus p.entry 108 := rfl
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 68 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨17,by decide⟩
      (.cbz .W64 false (.gpr 0) 40) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb4000140_eq _ u,take0]
    exact .nil _
  exact ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,next0,rfl,rfl⟩

theorem test_macos_1_success {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.pc = plus p.entry 68)
    (status : (reg u 0 ≠ 0#64)) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.wallTestPlan p .macosArm) t ∧
      Active .macos p s t ∧ t.pc = plus p.entry 72 ∧ t.mem = u.mem ∧ reg t 0 = reg u 0 := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 68 := atPC
  have ev0 : observe u (.cbz .W64 false (.gpr 0) 40) = ⟨plus p.entry 68,4,[]⟩ := by simp only [observe,pc0]
  have test0 : ((reg u 0 == 0#64)) = false := by
    change (reg u 0 == 0#64) = false
    simp at status ⊢;exact status
  let t1 : State := {u with pc := plus p.entry 72}
  have take0 : opb4000140 u = t1 := by
    unfold opb4000140
    rw [test0,pc0]
    simp [plus,BitVec.add_assoc,t1]
  have next0 : t1.pc = plus p.entry 72 := rfl
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 68 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨17,by decide⟩
      (.cbz .W64 false (.gpr 0) 40) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb4000140_eq _ u,take0]
    exact .nil _
  exact ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,next0,rfl,rfl⟩

theorem test_macos_2_error {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.pc = plus p.entry 100)
    (status : ((reg u 0).setWidth 32 ≠ 0#32)) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.checkPlan p .macosArm) t ∧
      Active .macos p s t ∧ t.pc = plus p.entry 108 ∧ t.mem = u.mem ∧ reg t 0 = reg u 0 := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 100 := atPC
  have ev0 : observe u (.cbz .W32 true (.gpr 0) 8) = ⟨plus p.entry 100,4,[]⟩ := by simp only [observe,pc0]
  have test0 : (((((reg u 0).setWidth 32).setWidth 64 == 0#64) != true)) = true := by
    rw [extend32];simp at status ⊢;exact status
  let t1 : State := {u with pc := plus p.entry 108}
  have take0 : op35000040 u = t1 := by
    unfold op35000040
    rw [test0,pc0]
    simp [plus,BitVec.add_assoc,t1]
  have next0 : t1.pc = plus p.entry 108 := rfl
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 100 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨25,by decide⟩
      (.cbz .W32 true (.gpr 0) 8) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op35000040_eq _ u,take0]
    exact .nil _
  exact ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,next0,rfl,rfl⟩

theorem test_macos_2_success {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (atPC : u.pc = plus p.entry 100)
    (status : ((reg u 0).setWidth 32 = 0#32)) :
    ∃ t, Segment (engine .macos p) p.ret u (Clock.checkPlan p .macosArm) t ∧
      Active .macos p s t ∧ t.pc = plus p.entry 104 ∧ t.mem = u.mem ∧ reg t 0 = reg u 0 := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 100 := atPC
  have ev0 : observe u (.cbz .W32 true (.gpr 0) 8) = ⟨plus p.entry 100,4,[]⟩ := by simp only [observe,pc0]
  have test0 : (((((reg u 0).setWidth 32).setWidth 64 == 0#64) != true)) = false := by
    rw [extend32];simp at status ⊢;exact status
  let t1 : State := {u with pc := plus p.entry 104}
  have take0 : op35000040 u = t1 := by
    unfold op35000040
    rw [test0,pc0]
    simp [plus,BitVec.add_assoc,t1]
  have next0 : t1.pc = plus p.entry 104 := rfl
  have run : Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 100 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨25,by decide⟩
      (.cbz .W32 true (.gpr 0) 8) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op35000040_eq _ u,take0]
    exact .nil _
  exact ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,next0,rfl,rfl⟩

theorem test_windows_2_error {l : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (atPC : u.pc = plus p.entry 112)
    (status : ((reg u 0).setWidth 32 ≠ 0#32)) :
    ∃ t, Segment (engine .windows p) p.ret u (Clock.checkPlan p .windowsArm) t ∧
      Active .windows p s t ∧ t.pc = plus p.entry 120 ∧ t.mem = u.mem ∧ reg t 0 = reg u 0 := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 112 := atPC
  have ev0 : observe u (.cbz .W32 true (.gpr 0) 8) = ⟨plus p.entry 112,4,[]⟩ := by simp only [observe,pc0]
  have test0 : (((((reg u 0).setWidth 32).setWidth 64 == 0#64) != true)) = true := by
    rw [extend32];simp at status ⊢;exact status
  let t1 : State := {u with pc := plus p.entry 120}
  have take0 : op35000040 u = t1 := by
    unfold op35000040
    rw [test0,pc0]
    simp [plus,BitVec.add_assoc,t1]
  have next0 : t1.pc = plus p.entry 120 := rfl
  have run : Segment (engine .windows p) p.ret u [cpu .clock .windowsArm p 112 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨28,by decide⟩
      (.cbz .W32 true (.gpr 0) 8) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op35000040_eq _ u,take0]
    exact .nil _
  exact ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,next0,rfl,rfl⟩

theorem test_windows_2_success {l : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (atPC : u.pc = plus p.entry 112)
    (status : ((reg u 0).setWidth 32 = 0#32)) :
    ∃ t, Segment (engine .windows p) p.ret u (Clock.checkPlan p .windowsArm) t ∧
      Active .windows p s t ∧ t.pc = plus p.entry 116 ∧ t.mem = u.mem ∧ reg t 0 = reg u 0 := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 112 := atPC
  have ev0 : observe u (.cbz .W32 true (.gpr 0) 8) = ⟨plus p.entry 112,4,[]⟩ := by simp only [observe,pc0]
  have test0 : (((((reg u 0).setWidth 32).setWidth 64 == 0#64) != true)) = false := by
    rw [extend32];simp at status ⊢;exact status
  let t1 : State := {u with pc := plus p.entry 116}
  have take0 : op35000040 u = t1 := by
    unfold op35000040
    rw [test0,pc0]
    simp [plus,BitVec.add_assoc,t1]
  have next0 : t1.pc = plus p.entry 116 := rfl
  have run : Segment (engine .windows p) p.ret u [cpu .clock .windowsArm p 112 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨28,by decide⟩
      (.cbz .W32 true (.gpr 0) 8) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op35000040_eq _ u,take0]
    exact .nil _
  exact ⟨t1,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩,next0,rfl,rfl⟩

end Quic.ShellTime.ARM64
