import Proofs.QuicShellClockX86Query

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false



theorem failedTime (x : BitVec 64) (f : Flags) (bad : 2^64-4095 ≤ x.toNat) :
    Cc.ae.eval (Flags.sub .q x (-4095) f) = true := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,Value.uval,truncQ]
  change (!decide (x.toNat < 18446744073709547521)) = true
  simp;omega

theorem monoOK {l : Load .linuxX86} (e : Loaded .clock .linux l p s) (h : Active .linux p s u)
    (atPC : u.rip = plus p.entry 33) (value : u.regs.rax = 0) :
    ∃ t, Segment (engine .linux p) p.ret u (Clock.monoTestPlan p .linuxX86) t ∧
      Active .linux p s t ∧ t.rip = plus p.entry 41 ∧ t.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 33 := atPC
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ = ⟨plus p.entry 33,6,[]⟩ := by simp only [observe,pc0]
  let t1 := op483d01f0ffff u
  have next0 : t1.rip = plus p.entry 39 := by
    change u.rip+6 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 39 := next0
  have ev1 : observe t1 ⟨.jcc .ae 109, 2⟩ = ⟨plus p.entry 39,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.ae.eval t1.flags) = false := by
    change Cc.ae.eval (Flags.sub .q u.regs.rax (-4095) u.flags) = false
    rw [value];rfl
  let t2 : Cpu := {t1 with rip := plus p.entry 41}
  have take1 : op736d t1 = t2 := by
    unfold op736d
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.rip = plus p.entry 41 := rfl
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxX86 p 33 6 .none,cpu .clock .linuxX86 p 39 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 33 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op483d01f0ffff_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 39 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 109, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op736d_eq t1 h.live,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,next1,rfl⟩

theorem monoFailed {l : Load .linuxX86} (e : Loaded .clock .linux l p s) (h : Active .linux p s u)
    (atPC : u.rip = plus p.entry 33) (x : Word) (value : u.regs.rax = x) (bad : 2^64-4095 ≤ x.toNat) :
    ∃ t, Segment (engine .linux p) p.ret u (Clock.monoTestPlan p .linuxX86) t ∧
      Active .linux p s t ∧ t.rip = plus p.entry 150 ∧ t.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 33 := atPC
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ = ⟨plus p.entry 33,6,[]⟩ := by simp only [observe,pc0]
  let t1 := op483d01f0ffff u
  have next0 : t1.rip = plus p.entry 39 := by
    change u.rip+6 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 39 := next0
  have ev1 : observe t1 ⟨.jcc .ae 109, 2⟩ = ⟨plus p.entry 39,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.ae.eval t1.flags) = true := by
    change Cc.ae.eval (Flags.sub .q u.regs.rax (-4095) u.flags) = true
    rw [value];exact failedTime x _ bad
  let t2 : Cpu := {t1 with rip := plus p.entry 150}
  have take1 : op736d t1 = t2 := by
    unfold op736d
    rw [test1,pc1]
    have valid : canonical (plus p.entry 150) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 150) (w := 1)
        (by change _ ≤ (image .clock .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 39+2+109 = plus p.entry 150 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,t2]
  have next1 : t2.rip = plus p.entry 150 := rfl
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxX86 p 33 6 .none,cpu .clock .linuxX86 p 39 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 33 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op483d01f0ffff_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 39 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 109, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op736d_eq t1 h.live,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,next1,rfl⟩

theorem wallOK {l : Load .linuxX86} (e : Loaded .clock .linux l p s) (h : Active .linux p s u)
    (atPC : u.rip = plus p.entry 87) (value : u.regs.rax = 0) :
    ∃ t, Segment (engine .linux p) p.ret u (Clock.wallTestPlan p .linuxX86) t ∧
      Active .linux p s t ∧ t.rip = plus p.entry 95 ∧ t.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 87 := atPC
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ = ⟨plus p.entry 87,6,[]⟩ := by simp only [observe,pc0]
  let t1 := op483d01f0ffff u
  have next0 : t1.rip = plus p.entry 93 := by
    change u.rip+6 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 93 := next0
  have ev1 : observe t1 ⟨.jcc .ae 55, 2⟩ = ⟨plus p.entry 93,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.ae.eval t1.flags) = false := by
    change Cc.ae.eval (Flags.sub .q u.regs.rax (-4095) u.flags) = false
    rw [value];rfl
  let t2 : Cpu := {t1 with rip := plus p.entry 95}
  have take1 : op7337 t1 = t2 := by
    unfold op7337
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.rip = plus p.entry 95 := rfl
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxX86 p 87 6 .none,cpu .clock .linuxX86 p 93 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 87 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op483d01f0ffff_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 93 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 55, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7337_eq t1 h.live,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,next1,rfl⟩

theorem wallFailed {l : Load .linuxX86} (e : Loaded .clock .linux l p s) (h : Active .linux p s u)
    (atPC : u.rip = plus p.entry 87) (x : Word) (value : u.regs.rax = x) (bad : 2^64-4095 ≤ x.toNat) :
    ∃ t, Segment (engine .linux p) p.ret u (Clock.wallTestPlan p .linuxX86) t ∧
      Active .linux p s t ∧ t.rip = plus p.entry 150 ∧ t.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 87 := atPC
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ = ⟨plus p.entry 87,6,[]⟩ := by simp only [observe,pc0]
  let t1 := op483d01f0ffff u
  have next0 : t1.rip = plus p.entry 93 := by
    change u.rip+6 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 93 := next0
  have ev1 : observe t1 ⟨.jcc .ae 55, 2⟩ = ⟨plus p.entry 93,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.ae.eval t1.flags) = true := by
    change Cc.ae.eval (Flags.sub .q u.regs.rax (-4095) u.flags) = true
    rw [value];exact failedTime x _ bad
  let t2 : Cpu := {t1 with rip := plus p.entry 150}
  have take1 : op7337 t1 = t2 := by
    unfold op7337
    rw [test1,pc1]
    have valid : canonical (plus p.entry 150) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 150) (w := 1)
        (by change _ ≤ (image .clock .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 93+2+55 = plus p.entry 150 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,t2]
  have next1 : t2.rip = plus p.entry 150 := rfl
  have run : Segment (engine .linux p) p.ret u [cpu .clock .linuxX86 p 87 6 .none,cpu .clock .linuxX86 p 93 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 87 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm (-4095)), 6⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op483d01f0ffff_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 93 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 55, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7337_eq t1 h.live,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,next1,rfl⟩

end Quic.ShellTime.X86_64
