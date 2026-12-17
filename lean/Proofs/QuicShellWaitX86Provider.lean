import Proofs.QuicShellWaitX86Linux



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

theorem lowResult (v : Val) : Value.trunc .d v = (v.setWidth 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (v &&& 4294967295#64).toNat = _
  rw [BitVec.toNat_and]
  change v.toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp [BitVec.zeroExtend,BitVec.toNat_setWidth]
  omega



theorem preserveRows (e : Loaded .wait os l p s) (input : Wait.Inputs (model os) p s w)
    (h : Prefix os p w w.sockets.length m) (fr : MemoryFrame (area os p) m z) :
    Wait.Rows os (z.readSize .q) (fun v => (z.readSize .d v).setWidth 32)
      (Wait.arrayBase (profile os) p) w.sockets := by
  intro i hi
  have len := input.permitted.1
  have old := h i hi hi
  have safe (b n : Nat) (fit : b+n ≤ Wait.stride os) (j : Nat) (hj : j < n) :
      ¬ area os p (row os p i+BitVec.ofNat 64 b+BitVec.ofNat 64 j) := by
    intro bad
    have low := bad.2.2
    rw [rowAddress,plus,BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at low
    have eq := frameAt e.geometry (i := Wait.arrayOffset (profile os)+Wait.stride os*i+(b+j)) (n := 1)
      (by decide) (by cases os <;> simp [Wait.stride,profile,Wait.arrayOffset,frameSize,image] at fit ⊢ <;> omega)
    unfold plus at eq
    rw [eq] at low
    cases os <;> simp [profile,Wait.stride,Wait.arrayOffset] at low <;> omega
  by_cases win : os = .windows
  · rw [Wait.Row,if_pos win] at old ⊢
    have same := MemoryFrame.read64 fr (row os p i) (by
      simpa using safe 0 8 (by rw [Wait.stride,if_pos win];decide))
    exact ⟨same.trans old.1,(keepFour fr _ (safe 8 4 (by rw [Wait.stride,if_pos win];decide))).trans old.2⟩
  · rw [Wait.Row,if_neg win] at old ⊢
    have same := keepFour fr (row os p i) (by
      simpa using safe 0 4 (by rw [Wait.stride,if_neg win];decide))
    exact ⟨same.trans old.1,(keepFour fr _ (safe 4 4 (by rw [Wait.stride,if_neg win];decide))).trans old.2⟩

theorem lowCount (n : Nat) (hn : n ≤ 60000) :
    Value.trunc .d (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  rw [lowResult]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend,BitVec.toNat_setWidth]
  omega

theorem provider_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) {us : Nat}
    (h : Loop .macos p s w us w.sockets.length 128 u)
    (ok : us ≤ 60000000)  (reply : Word) :
    let q := Query.poll w.sockets (millis us)
    Wait.Block (model .macos) p u ⟨q,.word reply⟩
      (Wait.setupPlan p .macosX86 ++ Wait.pollPlan p q .macosX86)
      (fun t => Armed .macos p s w t ∧ t.rip = plus p.entry 143 ∧
        t.regs.r14 = BitVec.ofNat 64 (millis us) ∧
        (t.regs.rax).setWidth 32 = reply.setWidth 32) := by
  intro q cs ys post resume
  let t1 := op488d3c24 u
  have pc0 : u.rip = plus p.entry 128 := h.loc
  have ev0 : observe u ⟨.lea .q .rdi {base := some .rsp}, 4⟩ = ⟨plus p.entry 128,4,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4489e6 t1
  have pc1 : t1.rip = plus p.entry 132 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rsi) (.reg .r12), 3⟩ = ⟨plus p.entry 132,3,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op4489f2 t2
  have pc2 : t2.rip = plus p.entry 135 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .rdx) (.reg .r14), 3⟩ = ⟨plus p.entry 135,3,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.rip = plus p.entry 138 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 128 4 .none,cpu .wait .macosX86 p 132 3 .none,cpu .wait .macosX86 p 135 3 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 128 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp}, 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488d3c24_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 132 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rsi) (.reg .r12), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4489e6_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 135 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.reg .r14), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4489f2_eq t2 h.live]
    exact .nil _
  have act : Armed .macos p s w t3 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩
  have len := input.permitted.1
  have ptr : (args .macos t3).a0 = Wait.arrayBase .macosX86 p := by
    change u.regs.rsp = _
    rw [h.sp];simp [Wait.arrayBase,Wait.arrayOffset,profile,plus]
  have count : (args .macos t3).a1 = BitVec.ofNat 64 w.sockets.length := by
    change Value.trunc .d u.regs.r12 = _
    rw [h.count];exact lowCount _ (by omega)
  have delay : u.regs.r14 = BitVec.ofNat 64 (millis us) := h.timed
  have ms : (args .macos t3).a2 = BitVec.ofNat 64 (millis us) := by
    change Value.trunc .d u.regs.r14 = _
    rw [delay];exact lowCount _ (by unfold millis;omega)
  have d1 : Allowed .macos p t3 (array .macos t3 .second) := by
    change Allowed .macos p t3 ⟨(args .macos t3).a0,8*(args .macos t3).a1.toNat⟩
    rw [ptr,count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact allowedRows e act.toStable len
  have d2 : Allowed .macos p t3 (interval .macos t3) := allowedEmpty
  obtain ⟨t,call,xfer⟩ := transfer_macos_1 e act loc q rfl
    (by
      intro m f
      refine ⟨rfl,rfl,ptr,count,ms,?_⟩
      rw [ptr]
      exact preserveRows e input h.rows f) (allowedPair d1 d2)
  have within : ∀ v, Wait.touched .macosX86 .second (args .macos t) v → transient .macos p v := by
    rw [xfer.params]
    exact fun v hit => hit.elim (d1.2 v) (d2.2 v)
  refine (run.append call).thenRun (ys := .native none .second q :: ys) ?_
  refine .invoke xfer.early xfer.gate xfer.call.ready (wordPossible _ _ reply) ?_
  intro v r
  change Reply .macos p t .second (.word reply) v at r
  obtain ⟨after,atPC⟩ := xfer.call.after e.geometry r within
  apply resume v
  refine ⟨after,atPC,?_,?_⟩
  · exact (r.keep.2.2.2.2.1).trans (xfer.delay.trans delay)
  · exact congrArg (BitVec.setWidth 32) (show v.regs.rax = reply from r.result)

theorem provider_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us : Nat}
    (h : Loop .windows p s w us w.sockets.length 127 u)
    (ok : us ≤ 60000000) (nonempty : w.sockets ≠ []) (reply : Word) :
    let q := Query.wsaPoll w.sockets (millis us)
    Wait.Block (model .windows) p u ⟨q,.word reply⟩
      (Wait.setupPlan p .windowsX86 ++ Wait.pollPlan p q .windowsX86)
      (fun t => Armed .windows p s w t ∧ t.rip = plus p.entry 143 ∧
        t.regs.r14 = BitVec.ofNat 64 (millis us) ∧
        (t.regs.rax).setWidth 32 = reply.setWidth 32) := by
  intro q cs ys post resume
  let t1 := op488d4c2430 u
  have pc0 : u.rip = plus p.entry 127 := h.loc
  have ev0 : observe u ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩ = ⟨plus p.entry 127,5,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4489e2 t1
  have pc1 : t1.rip = plus p.entry 132 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rdx) (.reg .r12), 3⟩ = ⟨plus p.entry 132,3,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op4589f0 t2
  have pc2 : t2.rip = plus p.entry 135 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .r8) (.reg .r14), 3⟩ = ⟨plus p.entry 135,3,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.rip = plus p.entry 138 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 127 5 .none,cpu .wait .windowsX86 p 132 3 .none,cpu .wait .windowsX86 p 135 3 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 127 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rcx {base := some .rsp, disp := 48}, 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488d4c2430_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 132 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.reg .r12), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4489e2_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 135 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.reg .r14), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4589f0_eq t2 h.live]
    exact .nil _
  have act : Armed .windows p s w t3 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩
  have len := input.permitted.1
  have ptr : (args .windows t3).a0 = Wait.arrayBase .windowsX86 p := by
    change u.regs.rsp+48 = _
    rw [h.sp];rfl
  have count : (args .windows t3).a1 = BitVec.ofNat 64 w.sockets.length := by
    change Value.trunc .d u.regs.r12 = _
    rw [h.count];exact lowCount _ (by omega)
  have delay : u.regs.r14 = BitVec.ofNat 64 (millis us) := h.timed
  have ms : (args .windows t3).a2 = BitVec.ofNat 64 (millis us) := by
    change Value.trunc .d u.regs.r14 = _
    rw [delay];exact lowCount _ (by unfold millis;omega)
  have d1 : Allowed .windows p t3 (array .windows t3 .first) := by
    change Allowed .windows p t3 ⟨(args .windows t3).a0,16*(args .windows t3).a1.toNat⟩
    rw [ptr,count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact allowedRows e act.toStable len
  have d2 : Allowed .windows p t3 (interval .windows t3) := allowedEmpty
  obtain ⟨t,call,xfer⟩ := transfer_windows_1 e act loc q rfl
    (by
      intro m f
      refine ⟨rfl,rfl,nonempty,ptr,count,ms,?_⟩
      rw [ptr]
      exact preserveRows e input h.rows f) (allowedPair d1 d2)
  have within : ∀ v, Wait.touched .windowsX86 .first (args .windows t) v → transient .windows p v := by
    rw [xfer.params]
    exact fun v hit => hit.elim (d1.2 v) (d2.2 v)
  refine (run.append call).thenRun (ys := .native none .first q :: ys) ?_
  refine .invoke xfer.early xfer.gate xfer.call.ready (wordPossible _ _ reply) ?_
  intro v r
  change Reply .windows p t .first (.word reply) v at r
  obtain ⟨after,atPC⟩ := xfer.call.after e.geometry r within
  apply resume v
  refine ⟨after,atPC,?_,?_⟩
  · exact (r.keep.2.2.2.2.1).trans (xfer.delay.trans delay)
  · exact r.result

end Quic.ShellTime.X86_64.WaitProof
