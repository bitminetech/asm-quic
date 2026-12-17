import Proofs.QuicShellBindX86Finish

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

theorem testAE (a b : Word) (f : Flags) :
    Cc.ae.eval (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]

theorem countAt (g : Geometry .bind (profile os) p) (before : Before os p m z) :
    z.readSize .q (p.arg+8) = m.readSize .q (p.arg+8) := by
  apply MemoryFrame.read64 before
  exact fun _ hj => g.apart _ (offset_in g.buffer (inside_offset g.buffer (d := 8)
    (w := 8) (show 8+8 ≤ 176 by decide) (by decide)) hj)

structure Begun (os : OS) (p : Key) (s : Cpu) (t : Cpu) (loc : Nat) : Prop
    extends Stable os p s t where
  here : t.rip = plus p.entry loc
  ctx : t.regs.rbx = p.arg
  input : t.regs.rbp = p.input
  output : t.regs.r12 = p.list
  status : t.regs.rax = 1
  untouched : Before os p s.mem t.mem

theorem begin_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (input : Inputs (platform .linuxX86) ((model .linux).reader s) p w)
    (full : Bool) (test : decide (4 ≤ w.sockets.length) = full) :
    ∃ t, Segment (engine .linux p env) p.ret s (beginPlan p .linuxX86) t ∧
      Begun .linux p s t (if full then 413 else 39) := by
  obtain ⟨u,first,h,initPC,ctx,peer,out,pristine⟩ := setup_linux (env := env) e
  have g := e.geometry
  have count : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [ctx,countAt g pristine]
    exact Option.some.inj input.count
  let t1 := op4889f5 u
  have pc0 : u.rip = plus p.entry 17 := initPC
  have ev0 : observe u ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ = ⟨plus p.entry 17,3,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4989d4 t1
  have pc1 : t1.rip = plus p.entry 20 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ = ⟨plus p.entry 20,3,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opb801000000 t2
  have pc2 : t2.rip = plus p.entry 23 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ = ⟨plus p.entry 23,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op48837b0804 t3
  have pc3 : t3.rip = plus p.entry 28 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 4), 5⟩ = ⟨plus p.entry 28,5,Operand.data .bind .linuxX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t3.regs.rbx = p.arg from ctx,plus]
  have loc : t4.rip = plus p.entry 33 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 17 3 .none,cpu .bind .linuxX86 p 20 3 .none,cpu .bind .linuxX86 p 23 5 .none,cpu .bind .linuxX86 p 28 5 (.buffer .read 8 8)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 17 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4889f5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 20 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4989d4_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 23 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opb801000000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 28 5 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 4), 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op48837b0804_eq t3 h.live]
    exact .nil _
  have cond : Cc.ae.eval t4.flags = full := by
    change Cc.ae.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbx+8)) 4 u.flags) = full
    rw [testAE,count,← test]
    have size := input.valid.1
    simp only [BitVec.toNat_ofNat,show (4#64).toNat = 4 by decide]
    rw [Nat.mod_eq_of_lt (show w.sockets.length < 2^64 by omega)]
    all_goals rfl
  let jump := {t4 with rip := plus p.entry (if full then 413 else 39)}
  have moved : op0f8376010000 t4 = jump := by
    unfold op0f8376010000
    rw [cond,loc]
    have valid : canonical (plus p.entry 413) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 413) (w := 1)
        (by change _ ≤ (image .bind .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 33+6+(374) = plus p.entry 413 by simp [plus,BitVec.add_assoc]]
    cases full
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .linux p env) p.ret t4 [cpu .bind .linuxX86 p 33 6 .none] jump := by
    have ev : observe t4 ⟨.jcc .ae 374, 6⟩ = ⟨plus p.entry 33,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t4) e h.broad 33 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 374, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f8376010000_eq t4 h.live,moved]
    exact .nil _
  exact ⟨jump,first.append (run.append edge),⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,ctx,peer,out,rfl,pristine⟩⟩

theorem begin_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (input : Inputs (platform .macosX86) ((model .macos).reader s) p w)
    (full : Bool) (test : decide (4 ≤ w.sockets.length) = full) :
    ∃ t, Segment (engine .macos p env) p.ret s (beginPlan p .macosX86) t ∧
      Begun .macos p s t (if full then 496 else 39) := by
  obtain ⟨u,first,h,initPC,ctx,peer,out,pristine⟩ := setup_macos (env := env) e
  have g := e.geometry
  have count : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [ctx,countAt g pristine]
    exact Option.some.inj input.count
  let t1 := op4889f5 u
  have pc0 : u.rip = plus p.entry 17 := initPC
  have ev0 : observe u ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ = ⟨plus p.entry 17,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4989d4 t1
  have pc1 : t1.rip = plus p.entry 20 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ = ⟨plus p.entry 20,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opb801000000 t2
  have pc2 : t2.rip = plus p.entry 23 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ = ⟨plus p.entry 23,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op48837b0804 t3
  have pc3 : t3.rip = plus p.entry 28 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 4), 5⟩ = ⟨plus p.entry 28,5,Operand.data .bind .macosX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t3.regs.rbx = p.arg from ctx,plus]
  have loc : t4.rip = plus p.entry 33 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 17 3 .none,cpu .bind .macosX86 p 20 3 .none,cpu .bind .macosX86 p 23 5 .none,cpu .bind .macosX86 p 28 5 (.buffer .read 8 8)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 17 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4889f5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 20 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4989d4_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 23 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opb801000000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 28 5 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 4), 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op48837b0804_eq t3 h.live]
    exact .nil _
  have cond : Cc.ae.eval t4.flags = full := by
    change Cc.ae.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbx+8)) 4 u.flags) = full
    rw [testAE,count,← test]
    have size := input.valid.1
    simp only [BitVec.toNat_ofNat,show (4#64).toNat = 4 by decide]
    rw [Nat.mod_eq_of_lt (show w.sockets.length < 2^64 by omega)]
    all_goals rfl
  let jump := {t4 with rip := plus p.entry (if full then 496 else 39)}
  have moved : op0f83c9010000 t4 = jump := by
    unfold op0f83c9010000
    rw [cond,loc]
    have valid : canonical (plus p.entry 496) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 496) (w := 1)
        (by change _ ≤ (image .bind .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 33+6+(457) = plus p.entry 496 by simp [plus,BitVec.add_assoc]]
    cases full
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p env) p.ret t4 [cpu .bind .macosX86 p 33 6 .none] jump := by
    have ev : observe t4 ⟨.jcc .ae 457, 6⟩ = ⟨plus p.entry 33,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t4) e h.broad 33 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 457, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f83c9010000_eq t4 h.live,moved]
    exact .nil _
  exact ⟨jump,first.append (run.append edge),⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,ctx,peer,out,rfl,pristine⟩⟩

theorem begin_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (input : Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    (full : Bool) (test : decide (4 ≤ w.sockets.length) = full) :
    ∃ t, Segment (engine .windows p env) p.ret s (beginPlan p .windowsX86) t ∧
      Begun .windows p s t (if full then 496 else 39) := by
  obtain ⟨u,first,h,initPC,ctx,peer,out,pristine⟩ := setup_windows (env := env) e
  have g := e.geometry
  have count : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [ctx,countAt g pristine]
    exact Option.some.inj input.count
  let t1 := op4889f5 u
  have pc0 : u.rip = plus p.entry 17 := initPC
  have ev0 : observe u ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ = ⟨plus p.entry 17,3,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4989d4 t1
  have pc1 : t1.rip = plus p.entry 20 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ = ⟨plus p.entry 20,3,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opb801000000 t2
  have pc2 : t2.rip = plus p.entry 23 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ = ⟨plus p.entry 23,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op48837b0804 t3
  have pc3 : t3.rip = plus p.entry 28 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 4), 5⟩ = ⟨plus p.entry 28,5,Operand.data .bind .windowsX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t3.regs.rbx = p.arg from ctx,plus]
  have loc : t4.rip = plus p.entry 33 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 17 3 .none,cpu .bind .windowsX86 p 20 3 .none,cpu .bind .windowsX86 p 23 5 .none,cpu .bind .windowsX86 p 28 5 (.buffer .read 8 8)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 17 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4889f5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 20 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4989d4_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 23 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 1), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opb801000000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 28 5 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 4), 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op48837b0804_eq t3 h.live]
    exact .nil _
  have cond : Cc.ae.eval t4.flags = full := by
    change Cc.ae.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbx+8)) 4 u.flags) = full
    rw [testAE,count,← test]
    have size := input.valid.1
    simp only [BitVec.toNat_ofNat,show (4#64).toNat = 4 by decide]
    rw [Nat.mod_eq_of_lt (show w.sockets.length < 2^64 by omega)]
    all_goals rfl
  let jump := {t4 with rip := plus p.entry (if full then 496 else 39)}
  have moved : op0f83c9010000 t4 = jump := by
    unfold op0f83c9010000
    rw [cond,loc]
    have valid : canonical (plus p.entry 496) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 496) (w := 1)
        (by change _ ≤ (image .bind .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 33+6+(457) = plus p.entry 496 by simp [plus,BitVec.add_assoc]]
    cases full
    · simp [jump,plus,BitVec.add_assoc]
    · simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .windows p env) p.ret t4 [cpu .bind .windowsX86 p 33 6 .none] jump := by
    have ev : observe t4 ⟨.jcc .ae 457, 6⟩ = ⟨plus p.entry 33,6,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t4) e h.broad 33 6 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 457, 6⟩ (by rfl) loc h.live ?_) ev
    rw [op0f83c9010000_eq t4 h.live,moved]
    exact .nil _
  exact ⟨jump,first.append (run.append edge),⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,ctx,peer,out,rfl,pristine⟩⟩

end Quic.ShellUDP.Bind.X86_64.BindProof
