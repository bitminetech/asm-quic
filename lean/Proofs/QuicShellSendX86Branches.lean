import Proofs.QuicShellSendX86Cursor
import Proofs.QuicShellSendCursor

namespace Quic.ShellUDP.X86_64.SendProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}

theorem testAE (a b : Word) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]

theorem testNE (a : Word) (f : Flags) :
    Cc.eval .ne (Flags.sub .q a 1 f) = decide (a ≠ 1) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.trunc_q, Value.isZero]
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq]
  bv_omega

theorem endTest_linux {l : Load .linuxX86} (e : Loaded .send .linux l p s)
    {off : Nat} (h : Cursor .linux p s w off u)
    (ord : off = Send.stop w) :
    ∃ t, Segment (engine .linux p) p.ret u (Send.testPlan p .linuxX86) t ∧
      LoopState .linux p s w off 122 t := by
  have g := e.geometry
  let t1 := op4c39e5 u
  have pc0 : u.rip = plus p.entry 31 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ = ⟨plus p.entry 31,3,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 34 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxX86 p 31 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 31 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c39e5_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = true := by
    change Cc.ae.eval (Flags.sub .q (u.regs.rbp) (u.regs.r12) u.flags) = true
    rw [testAE,h.here,h.limit]
    simp [ord]
  let jump : Cpu := {t1 with rip := plus p.entry 122}
  have moved : op7356 t1 = jump := by
    unfold op7356
    rw [test,loc]
    have valid : canonical (plus p.entry 122) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 122) (w := 1)
        (by change _ ≤ (image .send .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 34+2+(86) = plus p.entry 122 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .linux p) p.ret t1 [cpu .send .linuxX86 p 34 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 86, 2⟩ = ⟨plus p.entry 34,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 34 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 86, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7356_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩

theorem more_linux {l : Load .linuxX86} (e : Loaded .send .linux l p s)
    {off : Nat} (h : Cursor .linux p s w off u)
    (ord : plus p.list off < plus p.list (Send.stop w)) :
    ∃ t, Segment (engine .linux p) p.ret u (Send.testPlan p .linuxX86) t ∧
      LoopState .linux p s w off 36 t := by
  have g := e.geometry
  let t1 := op4c39e5 u
  have pc0 : u.rip = plus p.entry 31 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ = ⟨plus p.entry 31,3,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 34 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxX86 p 31 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 31 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c39e5_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = false := by
    change Cc.ae.eval (Flags.sub .q (u.regs.rbp) (u.regs.r12) u.flags) = false
    rw [testAE,h.here,h.limit]
    apply decide_eq_false
    exact Nat.not_le_of_lt ord
  let jump : Cpu := {t1 with rip := plus p.entry 36}
  have moved : op7356 t1 = jump := by
    unfold op7356
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p) p.ret t1 [cpu .send .linuxX86 p 34 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 86, 2⟩ = ⟨plus p.entry 34,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 34 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 86, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7356_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩

theorem exit_linux {l : Load .linuxX86} (e : Loaded .send .linux l p s)
    (atEnd : Cursor .linux p s w (Send.stop w) t) :
    Executes (engine .linux p) p.ret t [] (Send.testPlan p .linuxX86 ++ Send.finishPlan p .linuxX86)
      ((model .linux).Post p s w) := by
  obtain ⟨u,edge,h⟩ := endTest_linux e atEnd rfl
  let t1 := opb800000000 u
  have pc0 : u.rip = plus p.entry 122 := h.pc
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 122,5,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 127 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxX86 p 122 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 122 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    exact .nil _
  have stable : Stable .linux p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_linux e stable loc
  apply ((edge.append run).append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,congrArg some (status.trans rfl)⟩
  intro x away
  change v.mem.read x = _
  rw [mem]
  exact h.broad x (fun hit => away (.inl (.inl hit)))

theorem back_linux {l : Load .linuxX86} (e : Loaded .send .linux l p s)
    (next : Nat) (h : LoopState .linux p s w next 120 u) :
    ∃ t, Segment (engine .linux p) p.ret u (Send.backPlan p .linuxX86) t ∧ Cursor .linux p s w next t := by
  have g := e.geometry
  let v : Cpu := {u with rip := plus p.entry 31}
  have ev : observe u ⟨.jmp (.rel (-91)), 2⟩ = ⟨plus p.entry 120,2,[]⟩ := by simp only [observe,h.pc]
  have loc : v.rip = plus p.entry 31 := rfl
  have pos : (opeba5 u).rip = plus p.entry 31 := by
    change u.rip+2+(-91) = _
    rw [h.pc];simp [plus,BitVec.add_assoc]
  have eqv : opeba5 u = v := by
    unfold opeba5 v
    rw [h.pc]
    simp [plus,BitVec.add_assoc]
  have valid : canonical (opeba5 u).rip = true := by
    rw [pos]
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 31) (w := 1)
      (by change _ ≤ (image .send .linuxX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have stav : Stable .linux p s v := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  have cur : Cursor .linux p s w next v := ⟨stav,loc,h.ctx,h.here,h.limit,h.aligned⟩
  refine ⟨v,?_,cur⟩
  refine congrStep (bodyStep (t := u) e h.broad 120 2 (by decide) (by decide) (by decide)
    ⟨.jmp (.rel (-91)), 2⟩ (by rfl) h.pc h.live ?_) ev
  rw [opeba5_eq u h.live valid,eqv]
  exact .nil _

theorem endTest_macos {l : Load .macosX86} (e : Loaded .send .macos l p s)
    {off : Nat} (h : Cursor .macos p s w off u)
    (ord : off = Send.stop w) :
    ∃ t, Segment (engine .macos p) p.ret u (Send.testPlan p .macosX86) t ∧
      LoopState .macos p s w off 119 t := by
  have g := e.geometry
  let t1 := op4c39e5 u
  have pc0 : u.rip = plus p.entry 31 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ = ⟨plus p.entry 31,3,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 34 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosX86 p 31 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 31 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c39e5_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = true := by
    change Cc.ae.eval (Flags.sub .q (u.regs.rbp) (u.regs.r12) u.flags) = true
    rw [testAE,h.here,h.limit]
    simp [ord]
  let jump : Cpu := {t1 with rip := plus p.entry 119}
  have moved : op7353 t1 = jump := by
    unfold op7353
    rw [test,loc]
    have valid : canonical (plus p.entry 119) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 119) (w := 1)
        (by change _ ≤ (image .send .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 34+2+(83) = plus p.entry 119 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p) p.ret t1 [cpu .send .macosX86 p 34 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 83, 2⟩ = ⟨plus p.entry 34,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 34 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 83, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7353_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩

theorem more_macos {l : Load .macosX86} (e : Loaded .send .macos l p s)
    {off : Nat} (h : Cursor .macos p s w off u)
    (ord : plus p.list off < plus p.list (Send.stop w)) :
    ∃ t, Segment (engine .macos p) p.ret u (Send.testPlan p .macosX86) t ∧
      LoopState .macos p s w off 36 t := by
  have g := e.geometry
  let t1 := op4c39e5 u
  have pc0 : u.rip = plus p.entry 31 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ = ⟨plus p.entry 31,3,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 34 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosX86 p 31 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 31 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c39e5_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = false := by
    change Cc.ae.eval (Flags.sub .q (u.regs.rbp) (u.regs.r12) u.flags) = false
    rw [testAE,h.here,h.limit]
    apply decide_eq_false
    exact Nat.not_le_of_lt ord
  let jump : Cpu := {t1 with rip := plus p.entry 36}
  have moved : op7353 t1 = jump := by
    unfold op7353
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p) p.ret t1 [cpu .send .macosX86 p 34 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 83, 2⟩ = ⟨plus p.entry 34,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 34 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 83, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7353_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩

theorem exit_macos {l : Load .macosX86} (e : Loaded .send .macos l p s)
    (atEnd : Cursor .macos p s w (Send.stop w) t) :
    Executes (engine .macos p) p.ret t [] (Send.testPlan p .macosX86 ++ Send.finishPlan p .macosX86)
      ((model .macos).Post p s w) := by
  obtain ⟨u,edge,h⟩ := endTest_macos e atEnd rfl
  let t1 := opb800000000 u
  have pc0 : u.rip = plus p.entry 119 := h.pc
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 119,5,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 124 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosX86 p 119 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 119 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    exact .nil _
  have stable : Stable .macos p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_macos e stable loc
  apply ((edge.append run).append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,congrArg some (status.trans rfl)⟩
  intro x away
  change v.mem.read x = _
  rw [mem]
  exact h.broad x (fun hit => away (.inl (.inl hit)))

theorem back_macos {l : Load .macosX86} (e : Loaded .send .macos l p s)
    (next : Nat) (h : LoopState .macos p s w next 117 u) :
    ∃ t, Segment (engine .macos p) p.ret u (Send.backPlan p .macosX86) t ∧ Cursor .macos p s w next t := by
  have g := e.geometry
  let v : Cpu := {u with rip := plus p.entry 31}
  have ev : observe u ⟨.jmp (.rel (-88)), 2⟩ = ⟨plus p.entry 117,2,[]⟩ := by simp only [observe,h.pc]
  have loc : v.rip = plus p.entry 31 := rfl
  have pos : (opeba8 u).rip = plus p.entry 31 := by
    change u.rip+2+(-88) = _
    rw [h.pc];simp [plus,BitVec.add_assoc]
  have eqv : opeba8 u = v := by
    unfold opeba8 v
    rw [h.pc]
    simp [plus,BitVec.add_assoc]
  have valid : canonical (opeba8 u).rip = true := by
    rw [pos]
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 31) (w := 1)
      (by change _ ≤ (image .send .macosX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have stav : Stable .macos p s v := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  have cur : Cursor .macos p s w next v := ⟨stav,loc,h.ctx,h.here,h.limit,h.aligned⟩
  refine ⟨v,?_,cur⟩
  refine congrStep (bodyStep (t := u) e h.broad 117 2 (by decide) (by decide) (by decide)
    ⟨.jmp (.rel (-88)), 2⟩ (by rfl) h.pc h.live ?_) ev
  rw [opeba8_eq u h.live valid,eqv]
  exact .nil _

theorem endTest_windows {l : Load .windowsX86} (e : Loaded .send .windows l p s)
    {off : Nat} (h : Cursor .windows p s w off u)
    (ord : off = Send.stop w) :
    ∃ t, Segment (engine .windows p) p.ret u (Send.testPlan p .windowsX86) t ∧
      LoopState .windows p s w off 119 t := by
  have g := e.geometry
  let t1 := op4c39e5 u
  have pc0 : u.rip = plus p.entry 31 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ = ⟨plus p.entry 31,3,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 34 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsX86 p 31 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 31 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c39e5_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = true := by
    change Cc.ae.eval (Flags.sub .q (u.regs.rbp) (u.regs.r12) u.flags) = true
    rw [testAE,h.here,h.limit]
    simp [ord]
  let jump : Cpu := {t1 with rip := plus p.entry 119}
  have moved : op7353 t1 = jump := by
    unfold op7353
    rw [test,loc]
    have valid : canonical (plus p.entry 119) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 119) (w := 1)
        (by change _ ≤ (image .send .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 34+2+(83) = plus p.entry 119 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .windows p) p.ret t1 [cpu .send .windowsX86 p 34 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 83, 2⟩ = ⟨plus p.entry 34,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 34 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 83, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7353_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩

theorem more_windows {l : Load .windowsX86} (e : Loaded .send .windows l p s)
    {off : Nat} (h : Cursor .windows p s w off u)
    (ord : plus p.list off < plus p.list (Send.stop w)) :
    ∃ t, Segment (engine .windows p) p.ret u (Send.testPlan p .windowsX86) t ∧
      LoopState .windows p s w off 36 t := by
  have g := e.geometry
  let t1 := op4c39e5 u
  have pc0 : u.rip = plus p.entry 31 := h.pc
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ = ⟨plus p.entry 31,3,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 34 := by
    change u.rip+3 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsX86 p 31 3 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 31 3 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rbp) (.reg .r12), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c39e5_eq u h.live]
    exact .nil _
  have test : Cc.ae.eval t1.flags = false := by
    change Cc.ae.eval (Flags.sub .q (u.regs.rbp) (u.regs.r12) u.flags) = false
    rw [testAE,h.here,h.limit]
    apply decide_eq_false
    exact Nat.not_le_of_lt ord
  let jump : Cpu := {t1 with rip := plus p.entry 36}
  have moved : op7353 t1 = jump := by
    unfold op7353
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p) p.ret t1 [cpu .send .windowsX86 p 34 2 .none] jump := by
    have ev : observe t1 ⟨.jcc .ae 83, 2⟩ = ⟨plus p.entry 34,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t1) e h.broad 34 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 83, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7353_eq t1 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.here,h.limit,h.aligned⟩⟩

theorem exit_windows {l : Load .windowsX86} (e : Loaded .send .windows l p s)
    (atEnd : Cursor .windows p s w (Send.stop w) t) :
    Executes (engine .windows p) p.ret t [] (Send.testPlan p .windowsX86 ++ Send.finishPlan p .windowsX86)
      ((model .windows).Post p s w) := by
  obtain ⟨u,edge,h⟩ := endTest_windows e atEnd rfl
  let t1 := opb800000000 u
  have pc0 : u.rip = plus p.entry 119 := h.pc
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ = ⟨plus p.entry 119,5,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have loc : t1.rip = plus p.entry 124 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsX86 p 119 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 119 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opb800000000_eq u h.live]
    exact .nil _
  have stable : Stable .windows p s t1 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  obtain ⟨v,tail,back,abi,status,mem⟩ := finish_windows e stable loc
  apply ((edge.append run).append tail).thenRun (ys := [])
  refine .done (congrArg some back) ⟨abi,?_,congrArg some (status.trans rfl)⟩
  intro x away
  change v.mem.read x = _
  rw [mem]
  exact h.broad x (fun hit => away (.inl (.inl hit)))

theorem back_windows {l : Load .windowsX86} (e : Loaded .send .windows l p s)
    (next : Nat) (h : LoopState .windows p s w next 117 u) :
    ∃ t, Segment (engine .windows p) p.ret u (Send.backPlan p .windowsX86) t ∧ Cursor .windows p s w next t := by
  have g := e.geometry
  let v : Cpu := {u with rip := plus p.entry 31}
  have ev : observe u ⟨.jmp (.rel (-88)), 2⟩ = ⟨plus p.entry 117,2,[]⟩ := by simp only [observe,h.pc]
  have loc : v.rip = plus p.entry 31 := rfl
  have pos : (opeba8 u).rip = plus p.entry 31 := by
    change u.rip+2+(-88) = _
    rw [h.pc];simp [plus,BitVec.add_assoc]
  have eqv : opeba8 u = v := by
    unfold opeba8 v
    rw [h.pc]
    simp [plus,BitVec.add_assoc]
  have valid : canonical (opeba8 u).rip = true := by
    rw [pos]
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 31) (w := 1)
      (by change _ ≤ (image .send .windowsX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have stav : Stable .windows p s v := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  have cur : Cursor .windows p s w next v := ⟨stav,loc,h.ctx,h.here,h.limit,h.aligned⟩
  refine ⟨v,?_,cur⟩
  refine congrStep (bodyStep (t := u) e h.broad 117 2 (by decide) (by decide) (by decide)
    ⟨.jmp (.rel (-88)), 2⟩ (by rfl) h.pc h.live ?_) ev
  rw [opeba8_eq u h.live valid,eqv]
  exact .nil _

end Quic.ShellUDP.X86_64.SendProof
