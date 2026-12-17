import Proofs.QuicShellWaitX86Calc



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


open Quic.ShellWait (delay)

theorem diffExact (d now : Word) (ord : now.toNat ≤ d.toNat) :
    d-now = BitVec.ofNat 64 (d.toNat-now.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_sub,
    Nat.mod_eq_of_lt (show d.toNat-now.toNat < 2^64 by omega),
    show 2^64-now.toNat+d.toNat = d.toNat-now.toNat+2^64 by omega,Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem testAE (a b : Word) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subCF,fullVal]

theorem testB (a b : Word) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  simp [Cc.eval,Flags.sub,Flags.subCF,fullVal]

theorem remaining_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (h : Armed .linux p s w u) (initPC : u.rip = plus p.entry 74) (now : Word)
    (input : u.regs.rcx = now) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.subtractPlan p .linuxX86 ++ (if w.deadline < now then Wait.expiredPlan p .linuxX86 else [])) t ∧
      Armed .linux p s w t ∧ t.rip = plus p.entry 84 ∧
      t.regs.rax = BitVec.ofNat 64 (w.deadline.toNat-now.toNat) := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 74 := initPC
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩ = ⟨plus p.entry 74,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4889e8 u
  have next0 : t1.rip = plus p.entry 77 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 77 := next0
  have ev1 : observe t1 ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ = ⟨plus p.entry 77,3,[]⟩ := by simp only [observe,pc1]
  let t2 := op4829c8 t1
  have next1 : t2.rip = plus p.entry 80 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have ev : observe t2 ⟨.jcc .ae 2, 2⟩ = ⟨plus p.entry 80,2,[]⟩ := by simp only [observe,next1]
  have arithmetic : t2.regs.rax = w.deadline-now ∧
      Cc.ae.eval t2.flags = decide (now.toNat ≤ w.deadline.toNat) := by
    change u.regs.rbp-u.regs.rcx = _ ∧ Cc.ae.eval (Flags.sub .q u.regs.rbp u.regs.rcx u.flags) = _
    rw [testAE,h.deadline,input]
    exact ⟨rfl,rfl⟩
  by_cases lt : w.deadline < now
  · rw [if_pos lt]
    have ord : w.deadline.toNat < now.toNat := lt
    have jump : Cc.ae.eval t2.flags = false := by
      rw [arithmetic.2]
      exact decide_eq_false (by omega)
    let z : Cpu := {t2 with rip := plus p.entry 82}
    have turn : op7302 t2 = z := by
      unfold op7302
      rw [jump,next1]
      simp [plus,BitVec.add_assoc,z]
    let final := op31c0 z
    have evLast : observe z ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 82,2,[]⟩ := by simp only [observe];rfl
    have endPC : final.rip = plus p.entry 84 := by
      change plus p.entry 82+2 = _
      simp [plus,BitVec.add_assoc]
    have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 74 3 .none,cpu .wait .linuxX86 p 77 3 .none,cpu .wait .linuxX86 p 80 2 .none,cpu .wait .linuxX86 p 82 2 .none] final := by
      refine congrStep (bodyStep (t := u) e h.broad 74 3 (by decide) (by decide) (by decide)
        ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩ (by rfl) pc0 h.live ?_) ev0
      rw [op4889e8_eq u h.live]
      refine congrStep (bodyStep (t := t1) e h.broad 77 3 (by decide) (by decide) (by decide)
        ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ (by rfl) pc1 h.live ?_) ev1
      rw [op4829c8_eq t1 h.live]
      refine congrStep (bodyStep (t := t2) e h.broad 80 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ae 2, 2⟩ (by rfl) next1 h.live ?_) ev
      rw [op7302_eq t2 h.live,turn]
      refine congrStep (bodyStep (t := z) e h.broad 82 2 (by decide) (by decide) (by decide)
        ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) rfl h.live ?_) evLast
      rw [op31c0_eq z h.live]
      exact .nil _
    refine ⟨final,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,endPC,?_⟩
    rw [Nat.sub_eq_zero_of_le (by omega)];rfl
  · rw [if_neg lt]
    have ord : now.toNat ≤ w.deadline.toNat := Nat.le_of_not_gt lt
    have jump : Cc.ae.eval t2.flags = true := by
      rw [arithmetic.2]
      exact decide_eq_true (by omega)
    let z : Cpu := {t2 with rip := plus p.entry 84}
    have turn : op7302 t2 = z := by
      unfold op7302
      rw [jump,next1]
      have valid : canonical (plus p.entry 84) = true := by
        apply e.canonicalCode
        have hit := offset_in g.code (inside_offset g.code (d := 84) (w := 1)
          (by change _ ≤ (image .wait .linuxX86).code.length; decide) (by decide))
          (show 0 < 1 by decide)
        exact .inl (by simpa [plus] using hit)
      rw [show plus p.entry 80+2+2 = plus p.entry 84 by simp [plus,BitVec.add_assoc]]
      simp [Cpu.setRipChecked,valid,Cpu.setRip,z]
    have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 74 3 .none,cpu .wait .linuxX86 p 77 3 .none,cpu .wait .linuxX86 p 80 2 .none] z := by
      refine congrStep (bodyStep (t := u) e h.broad 74 3 (by decide) (by decide) (by decide)
        ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩ (by rfl) pc0 h.live ?_) ev0
      rw [op4889e8_eq u h.live]
      refine congrStep (bodyStep (t := t1) e h.broad 77 3 (by decide) (by decide) (by decide)
        ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ (by rfl) pc1 h.live ?_) ev1
      rw [op4829c8_eq t1 h.live]
      refine congrStep (bodyStep (t := t2) e h.broad 80 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ae 2, 2⟩ (by rfl) next1 h.live ?_) ev
      rw [op7302_eq t2 h.live,turn]
      exact .nil _
    refine ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,?_⟩
    exact arithmetic.1.trans (diffExact _ _ (by omega))

theorem clamp_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (h : Armed .linux p s w u) (initPC : u.rip = plus p.entry 84) (now : Word)
    (input : u.regs.rax = BitVec.ofNat 64 (w.deadline.toNat-now.toNat)) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.limitPlan p .linuxX86 ++ (if w.deadline.toNat-now.toNat < 60000000 then [] else Wait.clampPlan p .linuxX86)) t ∧
      Armed .linux p s w t ∧ t.rip = plus p.entry 97 ∧
      t.regs.rax = BitVec.ofNat 64 (delay w.deadline now) := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 84 := initPC
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rax) (.imm 60000000), 6⟩ = ⟨plus p.entry 84,6,[]⟩ := by simp only [observe,pc0]
  let t1 := op483d00879303 u
  have next0 : t1.rip = plus p.entry 90 := by
    change u.rip+6 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have ev : observe t1 ⟨.jcc .b 5, 2⟩ = ⟨plus p.entry 90,2,[]⟩ := by simp only [observe,next0]
  have arithmetic : Cc.b.eval t1.flags = decide (w.deadline.toNat-now.toNat < 60000000) := by
    change Cc.b.eval (Flags.sub .q u.regs.rax 60000000 u.flags) = _
    rw [testB,input,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  by_cases lt : w.deadline.toNat-now.toNat < 60000000
  · rw [if_pos lt]

    have jump : Cc.b.eval t1.flags = true := by
      rw [arithmetic]
      simp [lt]
    let z : Cpu := {t1 with rip := plus p.entry 97}
    have turn : op7205 t1 = z := by
      unfold op7205
      rw [jump,next0]
      have valid : canonical (plus p.entry 97) = true := by
        apply e.canonicalCode
        have hit := offset_in g.code (inside_offset g.code (d := 97) (w := 1)
          (by change _ ≤ (image .wait .linuxX86).code.length; decide) (by decide))
          (show 0 < 1 by decide)
        exact .inl (by simpa [plus] using hit)
      rw [show plus p.entry 90+2+5 = plus p.entry 97 by simp [plus,BitVec.add_assoc]]
      simp [Cpu.setRipChecked,valid,Cpu.setRip,z]
    have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 84 6 .none,cpu .wait .linuxX86 p 90 2 .none] z := by
      refine congrStep (bodyStep (t := u) e h.broad 84 6 (by decide) (by decide) (by decide)
        ⟨.bin .cmp .q (.reg .rax) (.imm 60000000), 6⟩ (by rfl) pc0 h.live ?_) ev0
      rw [op483d00879303_eq u h.live]
      refine congrStep (bodyStep (t := t1) e h.broad 90 2 (by decide) (by decide) (by decide)
        ⟨.jcc .b 5, 2⟩ (by rfl) next0 h.live ?_) ev
      rw [op7205_eq t1 h.live,turn]
      exact .nil _
    refine ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,?_⟩
    rw [delay,Nat.min_eq_right (by omega)];exact input
  · rw [if_neg lt]

    have jump : Cc.b.eval t1.flags = false := by
      rw [arithmetic]
      simp [lt]
    let z : Cpu := {t1 with rip := plus p.entry 92}
    have turn : op7205 t1 = z := by
      unfold op7205
      rw [jump,next0]
      simp [plus,BitVec.add_assoc,z]
    let final := opb800879303 z
    have evLast : observe z ⟨.mov .d (.reg .rax) (.imm 60000000), 5⟩ = ⟨plus p.entry 92,5,[]⟩ := by simp only [observe];rfl
    have endPC : final.rip = plus p.entry 97 := by
      change plus p.entry 92+5 = _
      simp [plus,BitVec.add_assoc]
    have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 84 6 .none,cpu .wait .linuxX86 p 90 2 .none,cpu .wait .linuxX86 p 92 5 .none] final := by
      refine congrStep (bodyStep (t := u) e h.broad 84 6 (by decide) (by decide) (by decide)
        ⟨.bin .cmp .q (.reg .rax) (.imm 60000000), 6⟩ (by rfl) pc0 h.live ?_) ev0
      rw [op483d00879303_eq u h.live]
      refine congrStep (bodyStep (t := t1) e h.broad 90 2 (by decide) (by decide) (by decide)
        ⟨.jcc .b 5, 2⟩ (by rfl) next0 h.live ?_) ev
      rw [op7205_eq t1 h.live,turn]
      refine congrStep (bodyStep (t := z) e h.broad 92 5 (by decide) (by decide) (by decide)
        ⟨.mov .d (.reg .rax) (.imm 60000000), 5⟩ (by rfl) rfl h.live ?_) evLast
      rw [opb800879303_eq z h.live]
      exact .nil _
    refine ⟨final,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,endPC,?_⟩
    rw [delay,Nat.min_eq_left (by omega)];rfl

theorem remaining_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (initPC : u.rip = plus p.entry 45) (now : Word)
    (input : u.regs.rax = now) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.subtractPlan p .macosX86 ++ (if w.deadline < now then Wait.expiredPlan p .macosX86 else [])) t ∧
      Armed .macos p s w t ∧ t.rip = plus p.entry 55 ∧
      t.regs.rcx = BitVec.ofNat 64 (w.deadline.toNat-now.toNat) := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 45 := initPC
  have ev0 : observe u ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩ = ⟨plus p.entry 45,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4889e9 u
  have next0 : t1.rip = plus p.entry 48 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 48 := next0
  have ev1 : observe t1 ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩ = ⟨plus p.entry 48,3,[]⟩ := by simp only [observe,pc1]
  let t2 := op4829c1 t1
  have next1 : t2.rip = plus p.entry 51 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have ev : observe t2 ⟨.jcc .ae 2, 2⟩ = ⟨plus p.entry 51,2,[]⟩ := by simp only [observe,next1]
  have arithmetic : t2.regs.rcx = w.deadline-now ∧
      Cc.ae.eval t2.flags = decide (now.toNat ≤ w.deadline.toNat) := by
    change u.regs.rbp-u.regs.rax = _ ∧ Cc.ae.eval (Flags.sub .q u.regs.rbp u.regs.rax u.flags) = _
    rw [testAE,h.deadline,input]
    exact ⟨rfl,rfl⟩
  by_cases lt : w.deadline < now
  · rw [if_pos lt]
    have ord : w.deadline.toNat < now.toNat := lt
    have jump : Cc.ae.eval t2.flags = false := by
      rw [arithmetic.2]
      exact decide_eq_false (by omega)
    let z : Cpu := {t2 with rip := plus p.entry 53}
    have turn : op7302 t2 = z := by
      unfold op7302
      rw [jump,next1]
      simp [plus,BitVec.add_assoc,z]
    let final := op31c9 z
    have evLast : observe z ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ = ⟨plus p.entry 53,2,[]⟩ := by simp only [observe];rfl
    have endPC : final.rip = plus p.entry 55 := by
      change plus p.entry 53+2 = _
      simp [plus,BitVec.add_assoc]
    have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 45 3 .none,cpu .wait .macosX86 p 48 3 .none,cpu .wait .macosX86 p 51 2 .none,cpu .wait .macosX86 p 53 2 .none] final := by
      refine congrStep (bodyStep (t := u) e h.broad 45 3 (by decide) (by decide) (by decide)
        ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩ (by rfl) pc0 h.live ?_) ev0
      rw [op4889e9_eq u h.live]
      refine congrStep (bodyStep (t := t1) e h.broad 48 3 (by decide) (by decide) (by decide)
        ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩ (by rfl) pc1 h.live ?_) ev1
      rw [op4829c1_eq t1 h.live]
      refine congrStep (bodyStep (t := t2) e h.broad 51 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ae 2, 2⟩ (by rfl) next1 h.live ?_) ev
      rw [op7302_eq t2 h.live,turn]
      refine congrStep (bodyStep (t := z) e h.broad 53 2 (by decide) (by decide) (by decide)
        ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ (by rfl) rfl h.live ?_) evLast
      rw [op31c9_eq z h.live]
      exact .nil _
    refine ⟨final,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,endPC,?_⟩
    rw [Nat.sub_eq_zero_of_le (by omega)];rfl
  · rw [if_neg lt]
    have ord : now.toNat ≤ w.deadline.toNat := Nat.le_of_not_gt lt
    have jump : Cc.ae.eval t2.flags = true := by
      rw [arithmetic.2]
      exact decide_eq_true (by omega)
    let z : Cpu := {t2 with rip := plus p.entry 55}
    have turn : op7302 t2 = z := by
      unfold op7302
      rw [jump,next1]
      have valid : canonical (plus p.entry 55) = true := by
        apply e.canonicalCode
        have hit := offset_in g.code (inside_offset g.code (d := 55) (w := 1)
          (by change _ ≤ (image .wait .macosX86).code.length; decide) (by decide))
          (show 0 < 1 by decide)
        exact .inl (by simpa [plus] using hit)
      rw [show plus p.entry 51+2+2 = plus p.entry 55 by simp [plus,BitVec.add_assoc]]
      simp [Cpu.setRipChecked,valid,Cpu.setRip,z]
    have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 45 3 .none,cpu .wait .macosX86 p 48 3 .none,cpu .wait .macosX86 p 51 2 .none] z := by
      refine congrStep (bodyStep (t := u) e h.broad 45 3 (by decide) (by decide) (by decide)
        ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩ (by rfl) pc0 h.live ?_) ev0
      rw [op4889e9_eq u h.live]
      refine congrStep (bodyStep (t := t1) e h.broad 48 3 (by decide) (by decide) (by decide)
        ⟨.bin .sub .q (.reg .rcx) (.reg .rax), 3⟩ (by rfl) pc1 h.live ?_) ev1
      rw [op4829c1_eq t1 h.live]
      refine congrStep (bodyStep (t := t2) e h.broad 51 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ae 2, 2⟩ (by rfl) next1 h.live ?_) ev
      rw [op7302_eq t2 h.live,turn]
      exact .nil _
    refine ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,?_⟩
    exact arithmetic.1.trans (diffExact _ _ (by omega))

theorem clamp_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (initPC : u.rip = plus p.entry 55) (now : Word)
    (input : u.regs.rcx = BitVec.ofNat 64 (w.deadline.toNat-now.toNat)) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.limitPlan p .macosX86 ++ (if w.deadline.toNat-now.toNat < 60000000 then [] else Wait.clampPlan p .macosX86)) t ∧
      Armed .macos p s w t ∧ t.rip = plus p.entry 69 ∧
      t.regs.rcx = BitVec.ofNat 64 (delay w.deadline now) := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 55 := initPC
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rcx) (.imm 60000000), 7⟩ = ⟨plus p.entry 55,7,[]⟩ := by simp only [observe,pc0]
  let t1 := op4881f900879303 u
  have next0 : t1.rip = plus p.entry 62 := by
    change u.rip+7 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have ev : observe t1 ⟨.jcc .b 5, 2⟩ = ⟨plus p.entry 62,2,[]⟩ := by simp only [observe,next0]
  have arithmetic : Cc.b.eval t1.flags = decide (w.deadline.toNat-now.toNat < 60000000) := by
    change Cc.b.eval (Flags.sub .q u.regs.rcx 60000000 u.flags) = _
    rw [testB,input,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  by_cases lt : w.deadline.toNat-now.toNat < 60000000
  · rw [if_pos lt]

    have jump : Cc.b.eval t1.flags = true := by
      rw [arithmetic]
      simp [lt]
    let z : Cpu := {t1 with rip := plus p.entry 69}
    have turn : op7205 t1 = z := by
      unfold op7205
      rw [jump,next0]
      have valid : canonical (plus p.entry 69) = true := by
        apply e.canonicalCode
        have hit := offset_in g.code (inside_offset g.code (d := 69) (w := 1)
          (by change _ ≤ (image .wait .macosX86).code.length; decide) (by decide))
          (show 0 < 1 by decide)
        exact .inl (by simpa [plus] using hit)
      rw [show plus p.entry 62+2+5 = plus p.entry 69 by simp [plus,BitVec.add_assoc]]
      simp [Cpu.setRipChecked,valid,Cpu.setRip,z]
    have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 55 7 .none,cpu .wait .macosX86 p 62 2 .none] z := by
      refine congrStep (bodyStep (t := u) e h.broad 55 7 (by decide) (by decide) (by decide)
        ⟨.bin .cmp .q (.reg .rcx) (.imm 60000000), 7⟩ (by rfl) pc0 h.live ?_) ev0
      rw [op4881f900879303_eq u h.live]
      refine congrStep (bodyStep (t := t1) e h.broad 62 2 (by decide) (by decide) (by decide)
        ⟨.jcc .b 5, 2⟩ (by rfl) next0 h.live ?_) ev
      rw [op7205_eq t1 h.live,turn]
      exact .nil _
    refine ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,?_⟩
    rw [delay,Nat.min_eq_right (by omega)];exact input
  · rw [if_neg lt]

    have jump : Cc.b.eval t1.flags = false := by
      rw [arithmetic]
      simp [lt]
    let z : Cpu := {t1 with rip := plus p.entry 64}
    have turn : op7205 t1 = z := by
      unfold op7205
      rw [jump,next0]
      simp [plus,BitVec.add_assoc,z]
    let final := opb900879303 z
    have evLast : observe z ⟨.mov .d (.reg .rcx) (.imm 60000000), 5⟩ = ⟨plus p.entry 64,5,[]⟩ := by simp only [observe];rfl
    have endPC : final.rip = plus p.entry 69 := by
      change plus p.entry 64+5 = _
      simp [plus,BitVec.add_assoc]
    have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 55 7 .none,cpu .wait .macosX86 p 62 2 .none,cpu .wait .macosX86 p 64 5 .none] final := by
      refine congrStep (bodyStep (t := u) e h.broad 55 7 (by decide) (by decide) (by decide)
        ⟨.bin .cmp .q (.reg .rcx) (.imm 60000000), 7⟩ (by rfl) pc0 h.live ?_) ev0
      rw [op4881f900879303_eq u h.live]
      refine congrStep (bodyStep (t := t1) e h.broad 62 2 (by decide) (by decide) (by decide)
        ⟨.jcc .b 5, 2⟩ (by rfl) next0 h.live ?_) ev
      rw [op7205_eq t1 h.live,turn]
      refine congrStep (bodyStep (t := z) e h.broad 64 5 (by decide) (by decide) (by decide)
        ⟨.mov .d (.reg .rcx) (.imm 60000000), 5⟩ (by rfl) rfl h.live ?_) evLast
      rw [opb900879303_eq z h.live]
      exact .nil _
    refine ⟨final,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,endPC,?_⟩
    rw [delay,Nat.min_eq_left (by omega)];rfl

theorem remaining_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (initPC : u.rip = plus p.entry 30) (now : Word)
    (input : u.mem.readSize .q (plus (p.frame .wait .windowsX86) 48) = now) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.subtractPlan p .windowsX86 ++ (if w.deadline < now then Wait.expiredPlan p .windowsX86 else [])) t ∧
      Armed .windows p s w t ∧ t.rip = plus p.entry 42 ∧
      t.regs.rcx = BitVec.ofNat 64 (w.deadline.toNat-now.toNat) := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 30 := initPC
  have ev0 : observe u ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩ = ⟨plus p.entry 30,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4889e9 u
  have next0 : t1.rip = plus p.entry 33 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 33 := next0
  have ev1 : observe t1 ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩ = ⟨plus p.entry 33,5,Operand.data .wait .windowsX86 p (.frame .read 48 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,show t1.regs.rsp = u.regs.rsp from rfl,h.sp,profile]
  let t2 := op482b4c2430 t1
  have next1 : t2.rip = plus p.entry 38 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have ev : observe t2 ⟨.jcc .ae 2, 2⟩ = ⟨plus p.entry 38,2,[]⟩ := by simp only [observe,next1]
  change u.mem.readSize .q (p.frame .wait (profile .windows)+48) = now at input
  have arithmetic : t2.regs.rcx = w.deadline-now ∧
      Cc.ae.eval t2.flags = decide (now.toNat ≤ w.deadline.toNat) := by
    change u.regs.rbp-(u.mem.readSize .q (u.regs.rsp+48)) = _ ∧ Cc.ae.eval (Flags.sub .q u.regs.rbp (u.mem.readSize .q (u.regs.rsp+48)) u.flags) = _
    rw [testAE,h.deadline,h.sp,input]
    exact ⟨rfl,rfl⟩
  by_cases lt : w.deadline < now
  · rw [if_pos lt]
    have ord : w.deadline.toNat < now.toNat := lt
    have jump : Cc.ae.eval t2.flags = false := by
      rw [arithmetic.2]
      exact decide_eq_false (by omega)
    let z : Cpu := {t2 with rip := plus p.entry 40}
    have turn : op7302 t2 = z := by
      unfold op7302
      rw [jump,next1]
      simp [plus,BitVec.add_assoc,z]
    let final := op31c9 z
    have evLast : observe z ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ = ⟨plus p.entry 40,2,[]⟩ := by simp only [observe];rfl
    have endPC : final.rip = plus p.entry 42 := by
      change plus p.entry 40+2 = _
      simp [plus,BitVec.add_assoc]
    have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 30 3 .none,cpu .wait .windowsX86 p 33 5 (.frame .read 48 8),cpu .wait .windowsX86 p 38 2 .none,cpu .wait .windowsX86 p 40 2 .none] final := by
      refine congrStep (bodyStep (t := u) e h.broad 30 3 (by decide) (by decide) (by decide)
        ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩ (by rfl) pc0 h.live ?_) ev0
      rw [op4889e9_eq u h.live]
      refine congrStep (bodyStep (t := t1) e h.broad 33 5 (by decide) (by decide) (by decide)
        ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩ (by rfl) pc1 h.live ?_) ev1
      rw [op482b4c2430_eq t1 h.live]
      refine congrStep (bodyStep (t := t2) e h.broad 38 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ae 2, 2⟩ (by rfl) next1 h.live ?_) ev
      rw [op7302_eq t2 h.live,turn]
      refine congrStep (bodyStep (t := z) e h.broad 40 2 (by decide) (by decide) (by decide)
        ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ (by rfl) rfl h.live ?_) evLast
      rw [op31c9_eq z h.live]
      exact .nil _
    refine ⟨final,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,endPC,?_⟩
    rw [Nat.sub_eq_zero_of_le (by omega)];rfl
  · rw [if_neg lt]
    have ord : now.toNat ≤ w.deadline.toNat := Nat.le_of_not_gt lt
    have jump : Cc.ae.eval t2.flags = true := by
      rw [arithmetic.2]
      exact decide_eq_true (by omega)
    let z : Cpu := {t2 with rip := plus p.entry 42}
    have turn : op7302 t2 = z := by
      unfold op7302
      rw [jump,next1]
      have valid : canonical (plus p.entry 42) = true := by
        apply e.canonicalCode
        have hit := offset_in g.code (inside_offset g.code (d := 42) (w := 1)
          (by change _ ≤ (image .wait .windowsX86).code.length; decide) (by decide))
          (show 0 < 1 by decide)
        exact .inl (by simpa [plus] using hit)
      rw [show plus p.entry 38+2+2 = plus p.entry 42 by simp [plus,BitVec.add_assoc]]
      simp [Cpu.setRipChecked,valid,Cpu.setRip,z]
    have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 30 3 .none,cpu .wait .windowsX86 p 33 5 (.frame .read 48 8),cpu .wait .windowsX86 p 38 2 .none] z := by
      refine congrStep (bodyStep (t := u) e h.broad 30 3 (by decide) (by decide) (by decide)
        ⟨.mov .q (.reg .rcx) (.reg .rbp), 3⟩ (by rfl) pc0 h.live ?_) ev0
      rw [op4889e9_eq u h.live]
      refine congrStep (bodyStep (t := t1) e h.broad 33 5 (by decide) (by decide) (by decide)
        ⟨.bin .sub .q (.reg .rcx) (.mem {base := some .rsp, disp := 48}), 5⟩ (by rfl) pc1 h.live ?_) ev1
      rw [op482b4c2430_eq t1 h.live]
      refine congrStep (bodyStep (t := t2) e h.broad 38 2 (by decide) (by decide) (by decide)
        ⟨.jcc .ae 2, 2⟩ (by rfl) next1 h.live ?_) ev
      rw [op7302_eq t2 h.live,turn]
      exact .nil _
    refine ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,?_⟩
    exact arithmetic.1.trans (diffExact _ _ (by omega))

theorem clamp_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (initPC : u.rip = plus p.entry 42) (now : Word)
    (input : u.regs.rcx = BitVec.ofNat 64 (w.deadline.toNat-now.toNat)) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.limitPlan p .windowsX86 ++ (if w.deadline.toNat-now.toNat < 60000000 then [] else Wait.clampPlan p .windowsX86)) t ∧
      Armed .windows p s w t ∧ t.rip = plus p.entry 56 ∧
      t.regs.rcx = BitVec.ofNat 64 (delay w.deadline now) := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 42 := initPC
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rcx) (.imm 60000000), 7⟩ = ⟨plus p.entry 42,7,[]⟩ := by simp only [observe,pc0]
  let t1 := op4881f900879303 u
  have next0 : t1.rip = plus p.entry 49 := by
    change u.rip+7 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have ev : observe t1 ⟨.jcc .b 5, 2⟩ = ⟨plus p.entry 49,2,[]⟩ := by simp only [observe,next0]
  have arithmetic : Cc.b.eval t1.flags = decide (w.deadline.toNat-now.toNat < 60000000) := by
    change Cc.b.eval (Flags.sub .q u.regs.rcx 60000000 u.flags) = _
    rw [testB,input,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  by_cases lt : w.deadline.toNat-now.toNat < 60000000
  · rw [if_pos lt]

    have jump : Cc.b.eval t1.flags = true := by
      rw [arithmetic]
      simp [lt]
    let z : Cpu := {t1 with rip := plus p.entry 56}
    have turn : op7205 t1 = z := by
      unfold op7205
      rw [jump,next0]
      have valid : canonical (plus p.entry 56) = true := by
        apply e.canonicalCode
        have hit := offset_in g.code (inside_offset g.code (d := 56) (w := 1)
          (by change _ ≤ (image .wait .windowsX86).code.length; decide) (by decide))
          (show 0 < 1 by decide)
        exact .inl (by simpa [plus] using hit)
      rw [show plus p.entry 49+2+5 = plus p.entry 56 by simp [plus,BitVec.add_assoc]]
      simp [Cpu.setRipChecked,valid,Cpu.setRip,z]
    have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 42 7 .none,cpu .wait .windowsX86 p 49 2 .none] z := by
      refine congrStep (bodyStep (t := u) e h.broad 42 7 (by decide) (by decide) (by decide)
        ⟨.bin .cmp .q (.reg .rcx) (.imm 60000000), 7⟩ (by rfl) pc0 h.live ?_) ev0
      rw [op4881f900879303_eq u h.live]
      refine congrStep (bodyStep (t := t1) e h.broad 49 2 (by decide) (by decide) (by decide)
        ⟨.jcc .b 5, 2⟩ (by rfl) next0 h.live ?_) ev
      rw [op7205_eq t1 h.live,turn]
      exact .nil _
    refine ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,?_⟩
    rw [delay,Nat.min_eq_right (by omega)];exact input
  · rw [if_neg lt]

    have jump : Cc.b.eval t1.flags = false := by
      rw [arithmetic]
      simp [lt]
    let z : Cpu := {t1 with rip := plus p.entry 51}
    have turn : op7205 t1 = z := by
      unfold op7205
      rw [jump,next0]
      simp [plus,BitVec.add_assoc,z]
    let final := opb900879303 z
    have evLast : observe z ⟨.mov .d (.reg .rcx) (.imm 60000000), 5⟩ = ⟨plus p.entry 51,5,[]⟩ := by simp only [observe];rfl
    have endPC : final.rip = plus p.entry 56 := by
      change plus p.entry 51+5 = _
      simp [plus,BitVec.add_assoc]
    have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 42 7 .none,cpu .wait .windowsX86 p 49 2 .none,cpu .wait .windowsX86 p 51 5 .none] final := by
      refine congrStep (bodyStep (t := u) e h.broad 42 7 (by decide) (by decide) (by decide)
        ⟨.bin .cmp .q (.reg .rcx) (.imm 60000000), 7⟩ (by rfl) pc0 h.live ?_) ev0
      rw [op4881f900879303_eq u h.live]
      refine congrStep (bodyStep (t := t1) e h.broad 49 2 (by decide) (by decide) (by decide)
        ⟨.jcc .b 5, 2⟩ (by rfl) next0 h.live ?_) ev
      rw [op7205_eq t1 h.live,turn]
      refine congrStep (bodyStep (t := z) e h.broad 51 5 (by decide) (by decide) (by decide)
        ⟨.mov .d (.reg .rcx) (.imm 60000000), 5⟩ (by rfl) rfl h.live ?_) evLast
      rw [opb900879303_eq z h.live]
      exact .nil _
    refine ⟨final,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,endPC,?_⟩
    rw [delay,Nat.min_eq_left (by omega)];rfl

end Quic.ShellTime.X86_64.WaitProof
