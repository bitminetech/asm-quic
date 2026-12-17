import Proofs.QuicShellClockX86Ask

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


theorem failedCheck {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (h : Active .linux p s u) (initPC : u.rip = plus p.entry 133)
    (x : Word) (value : u.regs.rax = x) (bad : x = 0 ∨ 2^64 - 4095 ≤ x.toNat) :
    ∃ z, Segment (engine .linux p) p.ret u (Clock.checkPlan p .linuxX86) z ∧ Failed .linux p s z := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 133 := initPC
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 133,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4885c0 u
  have next0 : t1.rip = plus p.entry 136 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 136 := next0
  have ev1 : observe t1 ⟨.jcc .le 12, 2⟩ = ⟨plus p.entry 136,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.le.eval t1.flags) = true := by
    change Cc.le.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = true
    rw [signedTest,value];exact noProgress _ bad
  let t2 : Cpu := {t1 with rip := plus p.entry 150}
  have take1 : op7e0c t1 = t2 := by
    unfold op7e0c
    rw [test1,pc1]
    have valid : canonical (plus p.entry 150) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 150) (w := 1)
        (by change _ ≤ (image .clock .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 136+2+12 = plus p.entry 150 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,t2]
  have next1 : t2.rip = plus p.entry 150 := rfl
  have run : Segment (engine .linux p) p.ret u
      [cpu .clock .linuxX86 p 133 3 .none,cpu .clock .linuxX86 p 136 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 133 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 136 2 (by decide) (by decide) (by decide)
      ⟨.jcc .le 12, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7e0c_eq t1 h.live,take1]
    exact .nil _
  exact ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩,next1⟩⟩

theorem nextCheck {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    (h : Active .linux p s u) (initPC : u.rip = plus p.entry 133)
    (i k : Nat) (idx : u.regs.rbp = BitVec.ofNat 64 i) (value : u.regs.rax = BitVec.ofNat 64 k)
    (positive : 0 < k) (small : k ≤ 32) :
    ∃ z, Segment (engine .linux p) p.ret u (Clock.checkPlan p .linuxX86 ++ Clock.nextReadPlan p .linuxX86) z ∧
      Active .linux p s z ∧ z.rip = plus p.entry 105 ∧
      z.regs.rbp = BitVec.ofNat 64 (i+k) ∧ z.mem = u.mem := by
  have g := e.geometry
  have good : 0 < (BitVec.ofNat 64 k).toNat ∧ (BitVec.ofNat 64 k).toNat ≤ 32 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact ⟨positive,small⟩
  have pc0 : u.rip = plus p.entry 133 := initPC
  have ev0 : observe u ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ = ⟨plus p.entry 133,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op4885c0 u
  have next0 : t1.rip = plus p.entry 136 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 136 := next0
  have ev1 : observe t1 ⟨.jcc .le 12, 2⟩ = ⟨plus p.entry 136,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.le.eval t1.flags) = false := by
    change Cc.le.eval (Flags.logic .q u.regs.rax u.undefBit.1 u.flags) = false
    rw [signedTest,value];exact progress _ good
  let t2 : Cpu := {t1 with rip := plus p.entry 138}
  have take1 : op7e0c t1 = t2 := by
    unfold op7e0c
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.rip = plus p.entry 138 := rfl
  have pc2 : t2.rip = plus p.entry 138 := next1
  have ev2 : observe t2 ⟨.bin .add .q (.reg .rbp) (.reg .rax), 3⟩ = ⟨plus p.entry 138,3,[]⟩ := by simp only [observe,pc2]
  let t3 := op4801c5 t2
  have next2 : t3.rip = plus p.entry 141 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have pc3 : t3.rip = plus p.entry 141 := next2
  have ev3 : observe t3 ⟨.jmp (.rel (-38)), 2⟩ = ⟨plus p.entry 141,2,[]⟩ := by simp only [observe,pc3]
  let t4 := opebda t3
  have valid3 : canonical (t3.rip+2+(-38)) = true := by
    rw [pc3]
    rw [show plus p.entry 141+2+(-38) = plus p.entry 105 by simp [plus,BitVec.add_assoc]]
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 105) (w := 1)
      (by change _ ≤ (image .clock .linuxX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have next3 : t4.rip = plus p.entry 105 := by
    change t3.rip+2+(-38) = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u
      [cpu .clock .linuxX86 p 133 3 .none,cpu .clock .linuxX86 p 136 2 .none,cpu .clock .linuxX86 p 138 3 .none,cpu .clock .linuxX86 p 141 2 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 133 3 (by decide) (by decide) (by decide)
      ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4885c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 136 2 (by decide) (by decide) (by decide)
      ⟨.jcc .le 12, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7e0c_eq t1 h.live,take1]
    refine congrStep (bodyStep (t := t2) e h.broad 138 3 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rbp) (.reg .rax), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4801c5_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 141 2 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel (-38)), 2⟩ (by rfl) pc3 h.live ?_) ev3
    rw [opebda_eq t3 h.live valid3]
    exact .nil _
  refine ⟨t4,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,fun ne => False.elim (ne rfl)⟩,next3,?_,rfl⟩
  change u.regs.rbp + u.regs.rax = _
  rw [idx,value,BitVec.ofNat_add]

end Quic.ShellTime.X86_64
