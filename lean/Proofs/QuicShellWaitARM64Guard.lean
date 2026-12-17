import Proofs.QuicShellWaitARM64Duration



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


theorem loop_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) {us i : Nat}
    (h : Loop .linux p s w us i 132 u) (caseOf : i < w.sockets.length) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.testPlan p .linuxArm) t ∧
      Loop .linux p s w us i 140 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have pc0 : u.pc = plus p.entry 132 := h.loc
  have ev0 : observe u (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) = ⟨plus p.entry 132,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opeb1502df u
  have next0 : t1.pc = plus p.entry 136 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.pc = plus p.entry 136 := next0
  have ev : observe t1 (.bCond .CS 44) = ⟨plus p.entry 136,4,[]⟩ := by simp only [observe,loc]
  have cond : (ConditionHolds .CS t1.pstate) = false := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 22) (~~~reg u 21) true).2 = _
    rw [subCs,h.idx,h.count,hi,hn]
    exact decide_eq_false (by omega)
  let z : State := {t1 with pc := plus p.entry 140}
  have turn : op54000162 t1 = z := by
    unfold op54000162
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 132 4 .none,cpu .wait .linuxArm p 136 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨33,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb1502df_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨34,by decide⟩
      (.bCond .CS 44) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [op54000162_eq _ t1,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem stop_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) {us i : Nat}
    (h : Loop .linux p s w us i 132 u) (caseOf : i = w.sockets.length) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.testPlan p .linuxArm) t ∧
      Loop .linux p s w us i 180 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have pc0 : u.pc = plus p.entry 132 := h.loc
  have ev0 : observe u (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) = ⟨plus p.entry 132,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opeb1502df u
  have next0 : t1.pc = plus p.entry 136 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.pc = plus p.entry 136 := next0
  have ev : observe t1 (.bCond .CS 44) = ⟨plus p.entry 136,4,[]⟩ := by simp only [observe,loc]
  have cond : (ConditionHolds .CS t1.pstate) = true := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 22) (~~~reg u 21) true).2 = _
    rw [subCs,h.idx,h.count,hi,hn]
    exact decide_eq_true (by omega)
  let z : State := {t1 with pc := plus p.entry 180}
  have turn : op54000162 t1 = z := by
    unfold op54000162
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 132 4 .none,cpu .wait .linuxArm p 136 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨33,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb1502df_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨34,by decide⟩
      (.bCond .CS 44) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [op54000162_eq _ t1,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem loop_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) {us i : Nat}
    (h : Loop .macos p s w us i 96 u) (caseOf : i < w.sockets.length) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.testPlan p .macosArm) t ∧
      Loop .macos p s w us i 104 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have pc0 : u.pc = plus p.entry 96 := h.loc
  have ev0 : observe u (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) = ⟨plus p.entry 96,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opeb1502df u
  have next0 : t1.pc = plus p.entry 100 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.pc = plus p.entry 100 := next0
  have ev : observe t1 (.bCond .CS 44) = ⟨plus p.entry 100,4,[]⟩ := by simp only [observe,loc]
  have cond : (ConditionHolds .CS t1.pstate) = false := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 22) (~~~reg u 21) true).2 = _
    rw [subCs,h.idx,h.count,hi,hn]
    exact decide_eq_false (by omega)
  let z : State := {t1 with pc := plus p.entry 104}
  have turn : op54000162 t1 = z := by
    unfold op54000162
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 96 4 .none,cpu .wait .macosArm p 100 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨24,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb1502df_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨25,by decide⟩
      (.bCond .CS 44) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [op54000162_eq _ t1,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem stop_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) {us i : Nat}
    (h : Loop .macos p s w us i 96 u) (caseOf : i = w.sockets.length) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.testPlan p .macosArm) t ∧
      Loop .macos p s w us i 144 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have pc0 : u.pc = plus p.entry 96 := h.loc
  have ev0 : observe u (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) = ⟨plus p.entry 96,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opeb1502df u
  have next0 : t1.pc = plus p.entry 100 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.pc = plus p.entry 100 := next0
  have ev : observe t1 (.bCond .CS 44) = ⟨plus p.entry 100,4,[]⟩ := by simp only [observe,loc]
  have cond : (ConditionHolds .CS t1.pstate) = true := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 22) (~~~reg u 21) true).2 = _
    rw [subCs,h.idx,h.count,hi,hn]
    exact decide_eq_true (by omega)
  let z : State := {t1 with pc := plus p.entry 144}
  have turn : op54000162 t1 = z := by
    unfold op54000162
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 96 4 .none,cpu .wait .macosArm p 100 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨24,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb1502df_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨25,by decide⟩
      (.bCond .CS 44) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [op54000162_eq _ t1,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem loop_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 92 u) (caseOf : i < w.sockets.length) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.testPlan p .windowsArm) t ∧
      Loop .windows p s w us i 100 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have pc0 : u.pc = plus p.entry 92 := h.loc
  have ev0 : observe u (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) = ⟨plus p.entry 92,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opeb1502df u
  have next0 : t1.pc = plus p.entry 96 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.pc = plus p.entry 96 := next0
  have ev : observe t1 (.bCond .CS 44) = ⟨plus p.entry 96,4,[]⟩ := by simp only [observe,loc]
  have cond : (ConditionHolds .CS t1.pstate) = false := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 22) (~~~reg u 21) true).2 = _
    rw [subCs,h.idx,h.count,hi,hn]
    exact decide_eq_false (by omega)
  let z : State := {t1 with pc := plus p.entry 100}
  have turn : op54000162 t1 = z := by
    unfold op54000162
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 92 4 .none,cpu .wait .windowsArm p 96 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨23,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb1502df_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨24,by decide⟩
      (.bCond .CS 44) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [op54000162_eq _ t1,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem stop_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 92 u) (caseOf : i = w.sockets.length) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.testPlan p .windowsArm) t ∧
      Loop .windows p s w us i 140 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have hi : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have pc0 : u.pc = plus p.entry 92 := h.loc
  have ev0 : observe u (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) = ⟨plus p.entry 92,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opeb1502df u
  have next0 : t1.pc = plus p.entry 96 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.pc = plus p.entry 96 := next0
  have ev : observe t1 (.bCond .CS 44) = ⟨plus p.entry 96,4,[]⟩ := by simp only [observe,loc]
  have cond : (ConditionHolds .CS t1.pstate) = true := by
    change ConditionHolds .CS (AddWithCarry64 (reg u 22) (~~~reg u 21) true).2 = _
    rw [subCs,h.idx,h.count,hi,hn]
    exact decide_eq_true (by omega)
  let z : State := {t1 with pc := plus p.entry 140}
  have turn : op54000162 t1 = z := by
    unfold op54000162
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 92 4 .none,cpu .wait .windowsArm p 96 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨23,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb1502df_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨24,by decide⟩
      (.bCond .CS 44) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [op54000162_eq _ t1,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem empty_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 140 u) (caseOf : w.sockets = []) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.emptyPlan p .windowsArm) t ∧
      Loop .windows p s w us i 168 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have loc : u.pc = plus p.entry 140 := h.loc
  have ev : observe u (.cbz .W64 false (.gpr 21) 28) = ⟨plus p.entry 140,4,[]⟩ := by simp only [observe,loc]
  have cond : ((reg u 21 == 0#64)) = true := by
    rw [h.count]
    rw [caseOf];rfl
  let z : State := {u with pc := plus p.entry 168}
  have turn : opb40000f5 u = z := by
    unfold opb40000f5
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 140 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨35,by decide⟩
      (.cbz .W64 false (.gpr 21) 28) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [opb40000f5_eq _ u,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

theorem some_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 140 u) (caseOf : w.sockets ≠ []) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.emptyPlan p .windowsArm) t ∧
      Loop .windows p s w us i 144 t := by
  have g := e.geometry
  have len := input.permitted.1
  have hn : (BitVec.ofNat 64 w.sockets.length).toNat = w.sockets.length := Nat.mod_eq_of_lt (by omega)
  have pos : 0 < w.sockets.length := by cases he : w.sockets with | nil => exact False.elim (caseOf he) | cons _ _ => simp
  have loc : u.pc = plus p.entry 140 := h.loc
  have ev : observe u (.cbz .W64 false (.gpr 21) 28) = ⟨plus p.entry 140,4,[]⟩ := by simp only [observe,loc]
  have cond : ((reg u 21 == 0#64)) = false := by
    rw [h.count]
    simp;intro eq;rw [eq] at hn;change 0 = _ at hn;omega
  let z : State := {u with pc := plus p.entry 144}
  have turn : opb40000f5 u = z := by
    unfold opb40000f5
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 140 4 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨35,by decide⟩
      (.cbz .W64 false (.gpr 21) 28) (by rfl) loc h.live (by intro h;cases h) ?_) ev
    rw [opb40000f5_eq _ u,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,rfl,h.timed,h.count,h.idx,h.rows⟩⟩

end Quic.ShellTime.ARM64.WaitProof
