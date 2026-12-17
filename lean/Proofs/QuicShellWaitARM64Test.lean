import Proofs.QuicShellWaitARM64Query



namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem skip_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (h : Armed .linux p s w u) (pos : u.pc = plus p.entry 52)
    (status : reg u 0 = 0#64) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.monoTestPlan p .linuxArm) t ∧
      Armed .linux p s w t ∧ t.pc = plus p.entry 56 ∧ t.mem = u.mem ∧
      reg t 0 = reg u 0 := by
  have g := e.geometry
  have loc : u.pc = plus p.entry 52 := pos
  have ev : observe u (.cbz .W64 true (.gpr 0) 156) = ⟨plus p.entry 52,4,[]⟩ := by simp only [observe,loc]
  have test : (((reg u 0 == 0#64) != true)) = false := by
    simp; exact status
  let z : State := {u with pc := plus p.entry 56}
  have turn : opb50004e0 u = z := by
    unfold opb50004e0
    rw [test,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 52 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨13,by decide⟩
      (.cbz .W64 true (.gpr 0) 156) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [opb50004e0_eq _ u,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,rfl,rfl⟩

theorem take_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (h : Armed .linux p s w u) (pos : u.pc = plus p.entry 52)
    (status : reg u 0 ≠ 0#64) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.monoTestPlan p .linuxArm) t ∧
      Armed .linux p s w t ∧ t.pc = plus p.entry 208 ∧ t.mem = u.mem ∧
      reg t 0 = reg u 0 := by
  have g := e.geometry
  have loc : u.pc = plus p.entry 52 := pos
  have ev : observe u (.cbz .W64 true (.gpr 0) 156) = ⟨plus p.entry 52,4,[]⟩ := by simp only [observe,loc]
  have test : (((reg u 0 == 0#64) != true)) = true := by
    simp; exact status
  let z : State := {u with pc := plus p.entry 208}
  have turn : opb50004e0 u = z := by
    unfold opb50004e0
    rw [test,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 52 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨13,by decide⟩
      (.cbz .W64 true (.gpr 0) 156) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [opb50004e0_eq _ u,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,rfl,rfl⟩

theorem skip_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (pos : u.pc = plus p.entry 44)
    (status : reg u 0 ≠ 0#64) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.monoTestPlan p .macosArm) t ∧
      Armed .macos p s w t ∧ t.pc = plus p.entry 48 ∧ t.mem = u.mem ∧
      reg t 0 = reg u 0 := by
  have g := e.geometry
  have loc : u.pc = plus p.entry 44 := pos
  have ev : observe u (.cbz .W64 false (.gpr 0) 116) = ⟨plus p.entry 44,4,[]⟩ := by simp only [observe,loc]
  have test : ((reg u 0 == 0#64)) = false := by
    simp; exact status
  let z : State := {u with pc := plus p.entry 48}
  have turn : opb40003a0 u = z := by
    unfold opb40003a0
    rw [test,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 44 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨11,by decide⟩
      (.cbz .W64 false (.gpr 0) 116) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [opb40003a0_eq _ u,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,rfl,rfl⟩

theorem take_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (pos : u.pc = plus p.entry 44)
    (status : reg u 0 = 0#64) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.monoTestPlan p .macosArm) t ∧
      Armed .macos p s w t ∧ t.pc = plus p.entry 160 ∧ t.mem = u.mem ∧
      reg t 0 = reg u 0 := by
  have g := e.geometry
  have loc : u.pc = plus p.entry 44 := pos
  have ev : observe u (.cbz .W64 false (.gpr 0) 116) = ⟨plus p.entry 44,4,[]⟩ := by simp only [observe,loc]
  have test : ((reg u 0 == 0#64)) = true := by
    simp; exact status
  let z : State := {u with pc := plus p.entry 160}
  have turn : opb40003a0 u = z := by
    unfold opb40003a0
    rw [test,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 44 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨11,by decide⟩
      (.cbz .W64 false (.gpr 0) 116) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [opb40003a0_eq _ u,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,rfl,rfl⟩

end Quic.ShellTime.ARM64.WaitProof
