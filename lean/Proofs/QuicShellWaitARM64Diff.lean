import Proofs.QuicShellWaitARM64Calc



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


open Quic.ShellWait (delay)

theorem diffExact (d now : Word) (ord : now.toNat ≤ d.toNat) :
    d-now = BitVec.ofNat 64 (d.toNat-now.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_sub,
    Nat.mod_eq_of_lt (show d.toNat-now.toNat < 2^64 by omega),
    show 2^64-now.toNat+d.toNat = d.toNat-now.toNat+2^64 by omega,Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem subCs (a b : Word) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega


theorem subCc (a b : Word) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  change (!ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2) = _
  rw [subCs];apply Bool.eq_iff_iff.mpr;simp

theorem subtractValue (d now : Word) :
    (if ConditionHolds .CC (AddWithCarry64 d (~~~now) true).2 then 0 else d-now) =
      BitVec.ofNat 64 (d.toNat-now.toNat) := by
  rw [subCc]
  split
  · rename_i lt
    rw [decide_eq_true_eq] at lt
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)];rfl
  · apply diffExact;rename_i h;simp at h;exact h

theorem limitValue (n : Nat) (fit : n < 2^64) :
    let x := BitVec.ofNat 64 n
    (if ConditionHolds .CC (AddWithCarry64 x (~~~60000000#64) true).2 then x else 60000000) =
      BitVec.ofNat 64 (min 60000000 n) := by
  dsimp only
  rw [subCc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  change (if decide (n < 60000000) then _ else _) = _
  split
  · rename_i lt
    rw [decide_eq_true_eq] at lt
    rw [Nat.min_eq_right (by omega)]
  · rename_i ge
    simp at ge
    rw [Nat.min_eq_left ge];rfl

theorem remaining_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (h : Armed .linux p s w u) (initPC : u.pc = plus p.entry 84) (now : Word)
    (input : reg u 9 = now) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.subtractPlan p .linuxArm ++ (if w.deadline < now then Wait.expiredPlan p .linuxArm else [])) t ∧
      Armed .linux p s w t ∧ t.pc = plus p.entry 92 ∧
      reg t 13 = BitVec.ofNat 64 (w.deadline.toNat-now.toNat) ∧ reg t 11 = reg u 11 ∧ reg t 12 = reg u 12 := by
  have g := e.geometry
  let t1 := opeb09028d u
  have pc0 : u.pc = plus p.entry 84 := initPC
  have ev0 : observe u (.addSubShift .W64 .SUBS (.gpr 13) (.gpr 20) (.gpr 9) .LSL 0) = ⟨plus p.entry 84,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9a8d33ed t1
  have pc1 : t1.pc = plus p.entry 88 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.condSelect .W64 .CSEL (.gpr 13) .xzr (.gpr 13) .CC) = ⟨plus p.entry 88,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 92 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 84 4 .none,cpu .wait .linuxArm p 88 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨21,by decide⟩
      (.addSubShift .W64 .SUBS (.gpr 13) (.gpr 20) (.gpr 9) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb09028d_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨22,by decide⟩
      (.condSelect .W64 .CSEL (.gpr 13) .xzr (.gpr 13) .CC) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9a8d33ed_eq _ t1]
    exact .nil _
  refine ⟨t2,?_,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,?_,rfl,rfl⟩
  · split <;> exact run
  · change (if ConditionHolds .CC (AddWithCarry64 (reg u 20) (~~~reg u 9) true).2
            then 0 else reg u 20-reg u 9) = _
    rw [h.deadline,input]
    exact subtractValue _ _

theorem clamp_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (h : Armed .linux p s w u) (initPC : u.pc = plus p.entry 92) (now : Word)
    (input : reg u 13 = BitVec.ofNat 64 (w.deadline.toNat-now.toNat)) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.limitPlan p .linuxArm ++ (if w.deadline.toNat-now.toNat < 60000000 then [] else Wait.clampPlan p .linuxArm)) t ∧
      Armed .linux p s w t ∧ t.pc = plus p.entry 108 ∧
      reg t 13 = BitVec.ofNat 64 (delay w.deadline now) ∧ reg t 11 = reg u 11 ∧ reg t 12 = reg u 12 := by
  have g := e.geometry
  let t1 := opd290e00e u
  have pc0 : u.pc = plus p.entry 92 := initPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 14) 34560 0) = ⟨plus p.entry 92,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opf2a0726e t1
  have pc1 : t1.pc = plus p.entry 96 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVK (.gpr 14) 915 16) = ⟨plus p.entry 96,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opeb0e01bf t2
  have pc2 : t2.pc = plus p.entry 100 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0) = ⟨plus p.entry 100,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op9a8e31ad t3
  have pc3 : t3.pc = plus p.entry 104 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.condSelect .W64 .CSEL (.gpr 13) (.gpr 13) (.gpr 14) .CC) = ⟨plus p.entry 104,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have loc : t4.pc = plus p.entry 108 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 92 4 .none,cpu .wait .linuxArm p 96 4 .none,cpu .wait .linuxArm p 100 4 .none,cpu .wait .linuxArm p 104 4 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨23,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 14) 34560 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd290e00e_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨24,by decide⟩
      (.moveWide .W64 .MOVK (.gpr 14) 915 16) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf2a0726e_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨25,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opeb0e01bf_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨26,by decide⟩
      (.condSelect .W64 .CSEL (.gpr 13) (.gpr 13) (.gpr 14) .CC) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op9a8e31ad_eq _ t3]
    exact .nil _
  refine ⟨t4,?_,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,?_,rfl,rfl⟩
  · split <;> exact run
  · have c : reg t2 14 = 60000000 := by
      simp [t2,opf2a0726e,t1,opd290e00e,reg,RegFile.write,RegFile.read]
    change (if ConditionHolds .CC (AddWithCarry64 (reg u 13) (~~~reg t2 14) true).2
            then reg u 13 else reg t2 14) = _
    rw [input,c]
    exact limitValue _ (by omega)

theorem remaining_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (initPC : u.pc = plus p.entry 56) (now : Word)
    (input : reg u 9 = now) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.subtractPlan p .macosArm ++ (if w.deadline < now then Wait.expiredPlan p .macosArm else [])) t ∧
      Armed .macos p s w t ∧ t.pc = plus p.entry 64 ∧
      reg t 13 = BitVec.ofNat 64 (w.deadline.toNat-now.toNat) ∧ reg t 11 = reg u 11 ∧ reg t 12 = reg u 12 := by
  have g := e.geometry
  let t1 := opeb09028d u
  have pc0 : u.pc = plus p.entry 56 := initPC
  have ev0 : observe u (.addSubShift .W64 .SUBS (.gpr 13) (.gpr 20) (.gpr 9) .LSL 0) = ⟨plus p.entry 56,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9a8d33ed t1
  have pc1 : t1.pc = plus p.entry 60 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.condSelect .W64 .CSEL (.gpr 13) .xzr (.gpr 13) .CC) = ⟨plus p.entry 60,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 64 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 56 4 .none,cpu .wait .macosArm p 60 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨14,by decide⟩
      (.addSubShift .W64 .SUBS (.gpr 13) (.gpr 20) (.gpr 9) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb09028d_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨15,by decide⟩
      (.condSelect .W64 .CSEL (.gpr 13) .xzr (.gpr 13) .CC) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9a8d33ed_eq _ t1]
    exact .nil _
  refine ⟨t2,?_,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,?_,rfl,rfl⟩
  · split <;> exact run
  · change (if ConditionHolds .CC (AddWithCarry64 (reg u 20) (~~~reg u 9) true).2
            then 0 else reg u 20-reg u 9) = _
    rw [h.deadline,input]
    exact subtractValue _ _

theorem clamp_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (initPC : u.pc = plus p.entry 64) (now : Word)
    (input : reg u 13 = BitVec.ofNat 64 (w.deadline.toNat-now.toNat)) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.limitPlan p .macosArm ++ (if w.deadline.toNat-now.toNat < 60000000 then [] else Wait.clampPlan p .macosArm)) t ∧
      Armed .macos p s w t ∧ t.pc = plus p.entry 80 ∧
      reg t 13 = BitVec.ofNat 64 (delay w.deadline now) ∧ reg t 11 = reg u 11 ∧ reg t 12 = reg u 12 := by
  have g := e.geometry
  let t1 := opd290e00e u
  have pc0 : u.pc = plus p.entry 64 := initPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 14) 34560 0) = ⟨plus p.entry 64,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opf2a0726e t1
  have pc1 : t1.pc = plus p.entry 68 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVK (.gpr 14) 915 16) = ⟨plus p.entry 68,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opeb0e01bf t2
  have pc2 : t2.pc = plus p.entry 72 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0) = ⟨plus p.entry 72,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op9a8e31ad t3
  have pc3 : t3.pc = plus p.entry 76 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.condSelect .W64 .CSEL (.gpr 13) (.gpr 13) (.gpr 14) .CC) = ⟨plus p.entry 76,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have loc : t4.pc = plus p.entry 80 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 64 4 .none,cpu .wait .macosArm p 68 4 .none,cpu .wait .macosArm p 72 4 .none,cpu .wait .macosArm p 76 4 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨16,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 14) 34560 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd290e00e_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨17,by decide⟩
      (.moveWide .W64 .MOVK (.gpr 14) 915 16) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf2a0726e_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨18,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opeb0e01bf_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨19,by decide⟩
      (.condSelect .W64 .CSEL (.gpr 13) (.gpr 13) (.gpr 14) .CC) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op9a8e31ad_eq _ t3]
    exact .nil _
  refine ⟨t4,?_,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,?_,rfl,rfl⟩
  · split <;> exact run
  · have c : reg t2 14 = 60000000 := by
      simp [t2,opf2a0726e,t1,opd290e00e,reg,RegFile.write,RegFile.read]
    change (if ConditionHolds .CC (AddWithCarry64 (reg u 13) (~~~reg t2 14) true).2
            then reg u 13 else reg t2 14) = _
    rw [input,c]
    exact limitValue _ (by omega)

theorem remaining_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (initPC : u.pc = plus p.entry 48) (now : Word)
    (input : reg u 13 = now) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.subtractPlan p .windowsArm ++ (if w.deadline < now then Wait.expiredPlan p .windowsArm else [])) t ∧
      Armed .windows p s w t ∧ t.pc = plus p.entry 56 ∧
      reg t 13 = BitVec.ofNat 64 (w.deadline.toNat-now.toNat) ∧ reg t 11 = reg u 11 ∧ reg t 12 = reg u 12 := by
  have g := e.geometry
  let t1 := opeb0d028d u
  have pc0 : u.pc = plus p.entry 48 := initPC
  have ev0 : observe u (.addSubShift .W64 .SUBS (.gpr 13) (.gpr 20) (.gpr 13) .LSL 0) = ⟨plus p.entry 48,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9a8d33ed t1
  have pc1 : t1.pc = plus p.entry 52 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.condSelect .W64 .CSEL (.gpr 13) .xzr (.gpr 13) .CC) = ⟨plus p.entry 52,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.pc = plus p.entry 56 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 48 4 .none,cpu .wait .windowsArm p 52 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨12,by decide⟩
      (.addSubShift .W64 .SUBS (.gpr 13) (.gpr 20) (.gpr 13) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opeb0d028d_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨13,by decide⟩
      (.condSelect .W64 .CSEL (.gpr 13) .xzr (.gpr 13) .CC) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9a8d33ed_eq _ t1]
    exact .nil _
  refine ⟨t2,?_,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,?_,rfl,rfl⟩
  · split <;> exact run
  · change (if ConditionHolds .CC (AddWithCarry64 (reg u 20) (~~~reg u 13) true).2
            then 0 else reg u 20-reg u 13) = _
    rw [h.deadline,input]
    exact subtractValue _ _

theorem clamp_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (initPC : u.pc = plus p.entry 56) (now : Word)
    (input : reg u 13 = BitVec.ofNat 64 (w.deadline.toNat-now.toNat)) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.limitPlan p .windowsArm ++ (if w.deadline.toNat-now.toNat < 60000000 then [] else Wait.clampPlan p .windowsArm)) t ∧
      Armed .windows p s w t ∧ t.pc = plus p.entry 72 ∧
      reg t 13 = BitVec.ofNat 64 (delay w.deadline now) ∧ reg t 11 = reg u 11 ∧ reg t 12 = reg u 12 := by
  have g := e.geometry
  let t1 := opd290e00e u
  have pc0 : u.pc = plus p.entry 56 := initPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 14) 34560 0) = ⟨plus p.entry 56,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opf2a0726e t1
  have pc1 : t1.pc = plus p.entry 60 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVK (.gpr 14) 915 16) = ⟨plus p.entry 60,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opeb0e01bf t2
  have pc2 : t2.pc = plus p.entry 64 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0) = ⟨plus p.entry 64,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op9a8e31ad t3
  have pc3 : t3.pc = plus p.entry 68 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.condSelect .W64 .CSEL (.gpr 13) (.gpr 13) (.gpr 14) .CC) = ⟨plus p.entry 68,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have loc : t4.pc = plus p.entry 72 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 56 4 .none,cpu .wait .windowsArm p 60 4 .none,cpu .wait .windowsArm p 64 4 .none,cpu .wait .windowsArm p 68 4 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨14,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 14) 34560 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd290e00e_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨15,by decide⟩
      (.moveWide .W64 .MOVK (.gpr 14) 915 16) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf2a0726e_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨16,by decide⟩
      (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opeb0e01bf_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨17,by decide⟩
      (.condSelect .W64 .CSEL (.gpr 13) (.gpr 13) (.gpr 14) .CC) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op9a8e31ad_eq _ t3]
    exact .nil _
  refine ⟨t4,?_,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,?_,rfl,rfl⟩
  · split <;> exact run
  · have c : reg t2 14 = 60000000 := by
      simp [t2,opf2a0726e,t1,opd290e00e,reg,RegFile.write,RegFile.read]
    change (if ConditionHolds .CC (AddWithCarry64 (reg u 13) (~~~reg t2 14) true).2
            then reg u 13 else reg t2 14) = _
    rw [input,c]
    exact limitValue _ (by omega)

end Quic.ShellTime.ARM64.WaitProof
