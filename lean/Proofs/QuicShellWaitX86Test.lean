import Proofs.QuicShellWaitX86Query



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

theorem truncQ (x : Word) : Value.trunc .q x = x := by
  exact BitVec.and_allOnes


theorem skip_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (h : Armed .linux p s w u) (pos : u.rip = plus p.entry 37)
    (status : u.regs.rax = 0#64) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.monoTestPlan p .linuxX86) t ∧
      Armed .linux p s w t ∧ t.rip = plus p.entry 46 ∧ t.mem = u.mem ∧
      t.regs.rax = u.regs.rax := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 37 := pos
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 37,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4885c0 u
  have next0 : t1.rip = plus p.entry 40 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 40 := next0
  have ev : observe t1 ⟨.jcc .ne 145, 6⟩ = ⟨plus p.entry 40,6,[]⟩ := by simp only [observe,loc]
  have test : (Cc.ne.eval t1.flags) = false := by
    change Cc.ne.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = _
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,truncQ,status]
  let z : Cpu := {t1 with rip := plus p.entry 46}
  have turn : op0f8591000000 t1 = z := by
    unfold op0f8591000000
    rw [test,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 37 3 .none,cpu .wait .linuxX86 p 40 6 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 37 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 40 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 145, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f8591000000_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,rfl,rfl⟩

theorem take_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (h : Armed .linux p s w u) (pos : u.rip = plus p.entry 37)
    (status : u.regs.rax ≠ 0#64) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.monoTestPlan p .linuxX86) t ∧
      Armed .linux p s w t ∧ t.rip = plus p.entry 191 ∧ t.mem = u.mem ∧
      t.regs.rax = u.regs.rax := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 37 := pos
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 37,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4885c0 u
  have next0 : t1.rip = plus p.entry 40 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 40 := next0
  have ev : observe t1 ⟨.jcc .ne 145, 6⟩ = ⟨plus p.entry 40,6,[]⟩ := by simp only [observe,loc]
  have test : (Cc.ne.eval t1.flags) = true := by
    change Cc.ne.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = _
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,truncQ,status]
  let z : Cpu := {t1 with rip := plus p.entry 191}
  have turn : op0f8591000000 t1 = z := by
    unfold op0f8591000000
    rw [test,loc]
    have valid : canonical (plus p.entry 191) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 191) (w := 1)
        (by change _ ≤ (image .wait .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 40+6+145 = plus p.entry 191 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,z]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 37 3 .none,cpu .wait .linuxX86 p 40 6 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 37 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 40 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 145, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f8591000000_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,rfl,rfl⟩

theorem skip_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (pos : u.rip = plus p.entry 30)
    (status : u.regs.rax ≠ 0#64) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.monoTestPlan p .macosX86) t ∧
      Armed .macos p s w t ∧ t.rip = plus p.entry 35 ∧ t.mem = u.mem ∧
      t.regs.rax = u.regs.rax := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 30 := pos
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 30,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4885c0 u
  have next0 : t1.rip = plus p.entry 33 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 33 := next0
  have ev : observe t1 ⟨.jcc .e 108, 2⟩ = ⟨plus p.entry 33,2,[]⟩ := by simp only [observe,loc]
  have test : (Cc.e.eval t1.flags) = false := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = _
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,truncQ,status]
  let z : Cpu := {t1 with rip := plus p.entry 35}
  have turn : op746c t1 = z := by
    unfold op746c
    rw [test,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 30 3 .none,cpu .wait .macosX86 p 33 2 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 30 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 33 2 (by decide) (by decide) (by decide)
      ⟨.jcc .e 108, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op746c_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,rfl,rfl⟩

theorem take_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (pos : u.rip = plus p.entry 30)
    (status : u.regs.rax = 0#64) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.monoTestPlan p .macosX86) t ∧
      Armed .macos p s w t ∧ t.rip = plus p.entry 143 ∧ t.mem = u.mem ∧
      t.regs.rax = u.regs.rax := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 30 := pos
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 30,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4885c0 u
  have next0 : t1.rip = plus p.entry 33 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 33 := next0
  have ev : observe t1 ⟨.jcc .e 108, 2⟩ = ⟨plus p.entry 33,2,[]⟩ := by simp only [observe,loc]
  have test : (Cc.e.eval t1.flags) = true := by
    change Cc.e.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = _
    simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,truncQ,status]
  let z : Cpu := {t1 with rip := plus p.entry 143}
  have turn : op746c t1 = z := by
    unfold op746c
    rw [test,loc]
    have valid : canonical (plus p.entry 143) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 143) (w := 1)
        (by change _ ≤ (image .wait .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 33+2+108 = plus p.entry 143 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,z]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 30 3 .none,cpu .wait .macosX86 p 33 2 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 30 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 33 2 (by decide) (by decide) (by decide)
      ⟨.jcc .e 108, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op746c_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,rfl,rfl⟩

end Quic.ShellTime.X86_64.WaitProof
