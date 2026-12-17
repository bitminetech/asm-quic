import Proofs.QuicShellWaitX86Duration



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


theorem loop_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) {us i : Nat}
    (h : Loop .linux p s w us i 131 u) (caseOf : i < w.sockets.length) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.testPlan p .linuxX86) t ∧
      Loop .linux p s w us i 136 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have pc0 : u.rip = plus p.entry 131 := h.loc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ = ⟨plus p.entry 131,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4d39e5 u
  have next0 : t1.rip = plus p.entry 134 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 134 := next0
  have ev : observe t1 ⟨.jcc .ae 27, 2⟩ = ⟨plus p.entry 134,2,[]⟩ := by simp only [observe,loc]
  have cond : (Cc.ae.eval t1.flags) = false := by
    change Cc.ae.eval (Flags.sub .q u.regs.r13 u.regs.r12 u.flags) = _
    rw [testAE,h.idx,h.count,hi,hn]
    exact decide_eq_false (by omega)
  let z : Cpu := {t1 with rip := plus p.entry 136}
  have turn : op731b t1 = z := by
    unfold op731b
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 131 3 .none,cpu .wait .linuxX86 p 134 2 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 131 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4d39e5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 134 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 27, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op731b_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem stop_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) {us i : Nat}
    (h : Loop .linux p s w us i 131 u) (caseOf : i = w.sockets.length) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.testPlan p .linuxX86) t ∧
      Loop .linux p s w us i 163 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have pc0 : u.rip = plus p.entry 131 := h.loc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ = ⟨plus p.entry 131,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4d39e5 u
  have next0 : t1.rip = plus p.entry 134 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 134 := next0
  have ev : observe t1 ⟨.jcc .ae 27, 2⟩ = ⟨plus p.entry 134,2,[]⟩ := by simp only [observe,loc]
  have cond : (Cc.ae.eval t1.flags) = true := by
    change Cc.ae.eval (Flags.sub .q u.regs.r13 u.regs.r12 u.flags) = _
    rw [testAE,h.idx,h.count,hi,hn]
    exact decide_eq_true (by omega)
  let z : Cpu := {t1 with rip := plus p.entry 163}
  have turn : op731b t1 = z := by
    unfold op731b
    rw [cond,loc]
    have valid : canonical (plus p.entry 163) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 163) (w := 1)
        (by change _ ≤ (image .wait .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 134+2+27 = plus p.entry 163 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,z]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 131 3 .none,cpu .wait .linuxX86 p 134 2 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 131 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4d39e5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 134 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 27, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op731b_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem loop_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) {us i : Nat}
    (h : Loop .macos p s w us i 96 u) (caseOf : i < w.sockets.length) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.testPlan p .macosX86) t ∧
      Loop .macos p s w us i 101 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have pc0 : u.rip = plus p.entry 96 := h.loc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ = ⟨plus p.entry 96,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4d39e5 u
  have next0 : t1.rip = plus p.entry 99 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 99 := next0
  have ev : observe t1 ⟨.jcc .ae 27, 2⟩ = ⟨plus p.entry 99,2,[]⟩ := by simp only [observe,loc]
  have cond : (Cc.ae.eval t1.flags) = false := by
    change Cc.ae.eval (Flags.sub .q u.regs.r13 u.regs.r12 u.flags) = _
    rw [testAE,h.idx,h.count,hi,hn]
    exact decide_eq_false (by omega)
  let z : Cpu := {t1 with rip := plus p.entry 101}
  have turn : op731b t1 = z := by
    unfold op731b
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 96 3 .none,cpu .wait .macosX86 p 99 2 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 96 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4d39e5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 99 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 27, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op731b_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem stop_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) {us i : Nat}
    (h : Loop .macos p s w us i 96 u) (caseOf : i = w.sockets.length) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.testPlan p .macosX86) t ∧
      Loop .macos p s w us i 128 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have pc0 : u.rip = plus p.entry 96 := h.loc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ = ⟨plus p.entry 96,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4d39e5 u
  have next0 : t1.rip = plus p.entry 99 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 99 := next0
  have ev : observe t1 ⟨.jcc .ae 27, 2⟩ = ⟨plus p.entry 99,2,[]⟩ := by simp only [observe,loc]
  have cond : (Cc.ae.eval t1.flags) = true := by
    change Cc.ae.eval (Flags.sub .q u.regs.r13 u.regs.r12 u.flags) = _
    rw [testAE,h.idx,h.count,hi,hn]
    exact decide_eq_true (by omega)
  let z : Cpu := {t1 with rip := plus p.entry 128}
  have turn : op731b t1 = z := by
    unfold op731b
    rw [cond,loc]
    have valid : canonical (plus p.entry 128) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 128) (w := 1)
        (by change _ ≤ (image .wait .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 99+2+27 = plus p.entry 128 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,z]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 96 3 .none,cpu .wait .macosX86 p 99 2 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 96 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4d39e5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 99 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 27, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op731b_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem loop_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 83 u) (caseOf : i < w.sockets.length) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.testPlan p .windowsX86) t ∧
      Loop .windows p s w us i 88 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have pc0 : u.rip = plus p.entry 83 := h.loc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ = ⟨plus p.entry 83,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4d39e5 u
  have next0 : t1.rip = plus p.entry 86 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 86 := next0
  have ev : observe t1 ⟨.jcc .ae 34, 2⟩ = ⟨plus p.entry 86,2,[]⟩ := by simp only [observe,loc]
  have cond : (Cc.ae.eval t1.flags) = false := by
    change Cc.ae.eval (Flags.sub .q u.regs.r13 u.regs.r12 u.flags) = _
    rw [testAE,h.idx,h.count,hi,hn]
    exact decide_eq_false (by omega)
  let z : Cpu := {t1 with rip := plus p.entry 88}
  have turn : op7322 t1 = z := by
    unfold op7322
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 83 3 .none,cpu .wait .windowsX86 p 86 2 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 83 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4d39e5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 86 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 34, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7322_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem stop_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 83 u) (caseOf : i = w.sockets.length) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.testPlan p .windowsX86) t ∧
      Loop .windows p s w us i 122 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have pc0 : u.rip = plus p.entry 83 := h.loc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ = ⟨plus p.entry 83,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4d39e5 u
  have next0 : t1.rip = plus p.entry 86 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 86 := next0
  have ev : observe t1 ⟨.jcc .ae 34, 2⟩ = ⟨plus p.entry 86,2,[]⟩ := by simp only [observe,loc]
  have cond : (Cc.ae.eval t1.flags) = true := by
    change Cc.ae.eval (Flags.sub .q u.regs.r13 u.regs.r12 u.flags) = _
    rw [testAE,h.idx,h.count,hi,hn]
    exact decide_eq_true (by omega)
  let z : Cpu := {t1 with rip := plus p.entry 122}
  have turn : op7322 t1 = z := by
    unfold op7322
    rw [cond,loc]
    have valid : canonical (plus p.entry 122) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 122) (w := 1)
        (by change _ ≤ (image .wait .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 86+2+34 = plus p.entry 122 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,z]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 83 3 .none,cpu .wait .windowsX86 p 86 2 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 83 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4d39e5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 86 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 34, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7322_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem empty_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 122 u) (caseOf : w.sockets = []) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.emptyPlan p .windowsX86) t ∧
      Loop .windows p s w us i 148 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have pc0 : u.rip = plus p.entry 122 := h.loc
  have ev0 : observe u ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩ = ⟨plus p.entry 122,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4d85e4 u
  have next0 : t1.rip = plus p.entry 125 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 125 := next0
  have ev : observe t1 ⟨.jcc .e 21, 2⟩ = ⟨plus p.entry 125,2,[]⟩ := by simp only [observe,loc]
  have cond : (Cc.e.eval t1.flags) = true := by
    change Cc.e.eval (Flags.logic .q u.regs.r12 u.undefBit.1 u.flags) = _
    simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,truncQ,h.count]
    rw [caseOf];rfl
  let z : Cpu := {t1 with rip := plus p.entry 148}
  have turn : op7415 t1 = z := by
    unfold op7415
    rw [cond,loc]
    have valid : canonical (plus p.entry 148) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 148) (w := 1)
        (by change _ ≤ (image .wait .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 125+2+21 = plus p.entry 148 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,z]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 122 3 .none,cpu .wait .windowsX86 p 125 2 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 122 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4d85e4_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 125 2 (by decide) (by decide) (by decide)
      ⟨.jcc .e 21, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7415_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem some_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 122 u) (caseOf : w.sockets ≠ []) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.emptyPlan p .windowsX86) t ∧
      Loop .windows p s w us i 127 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have pos : 0 < w.sockets.length := by cases he : w.sockets with | nil => exact False.elim (caseOf he) | cons _ _ => simp
  have pc0 : u.rip = plus p.entry 122 := h.loc
  have ev0 : observe u ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩ = ⟨plus p.entry 122,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4d85e4 u
  have next0 : t1.rip = plus p.entry 125 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 125 := next0
  have ev : observe t1 ⟨.jcc .e 21, 2⟩ = ⟨plus p.entry 125,2,[]⟩ := by simp only [observe,loc]
  have cond : (Cc.e.eval t1.flags) = false := by
    change Cc.e.eval (Flags.logic .q u.regs.r12 u.undefBit.1 u.flags) = _
    simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,truncQ,h.count]
    simp;intro eq;rw [eq] at hn;change 0 = _ at hn;omega
  let z : Cpu := {t1 with rip := plus p.entry 127}
  have turn : op7415 t1 = z := by
    unfold op7415
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 122 3 .none,cpu .wait .windowsX86 p 125 2 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 122 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4d85e4_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 125 2 (by decide) (by decide) (by decide)
      ⟨.jcc .e 21, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7415_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

end Quic.ShellTime.X86_64.WaitProof
