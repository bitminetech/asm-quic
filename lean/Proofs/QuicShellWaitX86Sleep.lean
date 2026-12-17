import Proofs.QuicShellWaitX86Macos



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


open Quic.ShellWait (millis)

def WinReady (p : Key) (s : Cpu) (w : Resources) (us : Nat) (u : Cpu) :=
  if w.sockets.isEmpty then
    Armed .windows p s w u ∧ u.rip = plus p.entry 148 ∧
      u.regs.r14 = BitVec.ofNat 64 (millis us)
  else Loop .windows p s w us w.sockets.length 127 u

theorem stopWin {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) (us : Nat) (u : Cpu)
    (h : Loop .windows p s w us w.sockets.length 83 u) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.testPlan p .windowsX86 ++ Wait.emptyPlan p .windowsX86) t ∧
      WinReady p s w us t := by
  obtain ⟨v,check,hv⟩ := stop_windows e input h rfl
  by_cases nil : w.sockets = []
  · obtain ⟨z,skip,hz⟩ := empty_windows e input hv nil
    refine ⟨z,check.append skip,?_⟩
    rw [WinReady,if_pos (by rw [nil];rfl)]
    exact ⟨hz.toArmed,hz.loc,hz.timed⟩
  · obtain ⟨z,pass,hz⟩ := some_windows e input hv nil
    refine ⟨z,check.append pass,?_⟩
    rw [WinReady,if_neg (by simpa using nil)]
    exact hz

theorem nap {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (us : Nat) (ok : us ≤ 60000000) (h : Armed .windows p s w u)
    (pos : u.rip = plus p.entry 148)
    (time : u.regs.r14 = BitVec.ofNat 64 (millis us)) :
    let q := Query.sleep (millis us)
    Executes (engine .windows p) p.ret u [⟨q,.unit⟩]
      (Wait.napPath .windowsX86 p q ++ Wait.finishPath .windowsX86 p) (Wait.Exit (model .windows) p s) := by
  intro q
  let t1 := op4489f1 u
  have pc0 : u.rip = plus p.entry 148 := pos
  have ev0 : observe u ⟨.mov .d (.reg .rcx) (.reg .r14), 3⟩ = ⟨plus p.entry 148,3,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 151 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 148 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 148 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rcx) (.reg .r14), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4489f1_eq u h.live]
    exact .nil _
  have active : Armed .windows p s w t1 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩
  have ms : (args .windows t1).a0 = BitVec.ofNat 64 (millis us) := by
    change Value.trunc .d u.regs.r14 = _
    rw [time];exact lowCount _ (by unfold millis;omega)
  have allowed : Permitted .windows p t1 .second := by
    exact allowedPair (allowedEmpty (os := .windows) (p := p) (t := t1)) allowedEmpty
  obtain ⟨t,call,xfer⟩ := transfer_windows_2 e active loc q rfl
    (fun _ _ => ⟨rfl,rfl,ms⟩) allowed
  have within : ∀ v, Wait.touched .windowsX86 .second (args .windows t) v → transient .windows p v := by
    intro v hit
    rcases hit with a | a <;> exact False.elim (Nat.not_lt_zero _ a.2)
  refine (run.append call).thenRun (ys := .native none .second q :: Wait.finishPath .windowsX86 p) ?_
  refine .invoke xfer.early xfer.gate xfer.call.ready (sleepPossible _) ?_
  intro v r
  change Reply .windows p t .second .unit v at r
  obtain ⟨after,atPC⟩ := xfer.call.after e.geometry r within
  exact exit_windows e after.toStable atPC

theorem pollFlags (x : Word) (f : Flags) :
    Cc.ne.eval (Flags.sub .d (Value.trunc .d x) (Value.trunc .d (-1)) f) =
      (!(x.setWidth 32 == -1)) := by
  simp only [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,lowResult,BitVec.zeroExtend]
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

theorem poll_ok {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (atPC : u.rip = plus p.entry 143)
    (test : (u.regs.rax).setWidth 32 ≠ -1) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.checkPlan p .windowsX86) t ∧
      Armed .windows p s w t ∧ t.rip = plus p.entry 156 ∧
      t.regs.r14 = u.regs.r14 := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 143 := atPC
  have ev0 : observe u ⟨.bin .cmp .d (.reg .rax) (.imm (-1)), 3⟩ = ⟨plus p.entry 143,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op83f8ff u
  have next0 : t1.rip = plus p.entry 146 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 146 := next0
  have ev : observe t1 ⟨.jcc .ne 8, 2⟩ = ⟨plus p.entry 146,2,[]⟩ := by simp only [observe,loc]
  have cond : (Cc.ne.eval t1.flags) = true := by
    change Cc.ne.eval (Flags.sub .d (Value.trunc .d u.regs.rax) (Value.trunc .d (-1)) u.flags) = _
    rw [pollFlags];simp only [Bool.not_eq_true',Bool.not_eq_false',beq_eq_false_iff_ne,beq_iff_eq];exact test
  let z : Cpu := {t1 with rip := plus p.entry 156}
  have turn : op7508 t1 = z := by
    unfold op7508
    rw [cond,loc]
    have valid : canonical (plus p.entry 156) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 156) (w := 1)
        (by change _ ≤ (image .wait .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 146+2+8 = plus p.entry 156 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,z]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 143 3 .none,cpu .wait .windowsX86 p 146 2 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 143 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .d (.reg .rax) (.imm (-1)), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op83f8ff_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 146 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 8, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7508_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,rfl⟩

theorem poll_error {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (atPC : u.rip = plus p.entry 143)
    (test : (u.regs.rax).setWidth 32 = -1) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.checkPlan p .windowsX86) t ∧
      Armed .windows p s w t ∧ t.rip = plus p.entry 148 ∧
      t.regs.r14 = u.regs.r14 := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 143 := atPC
  have ev0 : observe u ⟨.bin .cmp .d (.reg .rax) (.imm (-1)), 3⟩ = ⟨plus p.entry 143,3,[]⟩ := by simp only [observe,pc0]
  let t1 := op83f8ff u
  have next0 : t1.rip = plus p.entry 146 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have loc : t1.rip = plus p.entry 146 := next0
  have ev : observe t1 ⟨.jcc .ne 8, 2⟩ = ⟨plus p.entry 146,2,[]⟩ := by simp only [observe,loc]
  have cond : (Cc.ne.eval t1.flags) = false := by
    change Cc.ne.eval (Flags.sub .d (Value.trunc .d u.regs.rax) (Value.trunc .d (-1)) u.flags) = _
    rw [pollFlags];simp only [Bool.not_eq_true',Bool.not_eq_false',beq_eq_false_iff_ne,beq_iff_eq];exact test
  let z : Cpu := {t1 with rip := plus p.entry 148}
  have turn : op7508 t1 = z := by
    unfold op7508
    rw [cond,loc]
    simp [plus,BitVec.add_assoc,z]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 143 3 .none,cpu .wait .windowsX86 p 146 2 .none] z := by
    refine congrStep (bodyStep (t := u) e h.broad 143 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .d (.reg .rax) (.imm (-1)), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op83f8ff_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 146 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ne 8, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7508_eq t1 h.live,turn]
    exact .nil _
  exact ⟨z,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,rfl,rfl⟩

end Quic.ShellTime.X86_64.WaitProof
