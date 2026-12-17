import Proofs.QuicShellBindARM64Full

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

abbrev Private (os : OS) (p : Key) :=
  MemoryFrame (fun x => (p.stack .bind (profile os)).Contains x ∨ p.part.Contains x)

structure Filling (os : OS) (p : Key) (s : State) (m : Memory) (k : Nat) : Prop where
  frame : Private os p s.mem m
  stored : Stored os p s m
  slots : ∀ j < k, m.read64 (plus p.list (8*j)) = if j < 2 then -1 else 0

theorem Filling.broad (h : Filling os p s m k) : Frame os p s.mem m :=
  MemoryFrame.weaken h.frame (fun _ a => a.imp_right Or.inl)

theorem reportRoom (g : Geometry .bind (profile os) p) (hn : n < 5) :
    inside p.part (plus p.list (8*n)) 8 :=
  inside_offset g.part (d := 8*n) (w := 8) (by change 8*n+8 ≤ 40;omega) (by decide)

theorem Filling.push (g : Geometry .bind (profile os) p) (h : Filling os p s m n)
    (hn : n < 5) {a v : Word} (address : a = plus p.list (8*n))
    (value : v = if n < 2 then -1 else 0) :
    Filling os p s (m.write64 a v) (n+1) := by
  subst a v
  have f : MemoryFrame p.part.Contains m (m.write64 (plus p.list (8*n))
      (if n < 2 then -1 else 0)) :=
    MemoryFrame.word _ _ _ (fun _ hj => offset_in g.part (reportRoom g hn) hj)
  refine ⟨MemoryFrame.trans h.frame (MemoryFrame.weaken f (fun _ => Or.inr)),?_,?_⟩
  · intro i hi
    refine (MemoryFrame.read64 f _ ?_).trans (h.stored i hi)
    intro j hj hit
    exact (g.listApart _ hit).1 (.inl (offset_in g.stackValid (cellRoom g hi) hj))
  intro i hi
  by_cases eq : i = n
  · subst i;exact Quic.StreamCredit.ARM64.read64_write64 _ _ _
  have small := MemoryFrame.word
    (allowed := fun x => ∃ b < 8, x = plus p.list (8*n) + BitVec.ofNat 64 b)
    m (plus p.list (8*n)) (if n < 2 then -1 else 0) (fun b hb => ⟨b,hb,rfl⟩)
  refine (MemoryFrame.read64 small _ ?_).trans (h.slots i (by omega))
  intro a ha hit
  obtain ⟨b,hb,same⟩ := hit
  unfold plus at same
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at same
  have bad := congrArg (fun v : Address => (v-p.list).toNat) same
  simp only [BitVec.add_comm p.list,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at bad
  omega

structure Cleared (os : OS) (p : Key) (s t : State) (loc : Nat) : Prop
    extends Stable os p s t where
  here : t.pc = plus p.entry loc
  ctx : reg t 19 = p.arg
  input : reg t 20 = p.input
  output : reg t 21 = p.list
  filled : Filling os p s t.mem 5

theorem clear_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Begun .linux p s u 56) :
    ∃ t, Segment (engine .linux p env) p.ret u (initializePlan p .linuxArm) t ∧
      Cleared .linux p s t 80 := by
  have g := e.geometry
  have f0 : Filling .linux p s u.mem 0 :=
    ⟨MemoryFrame.weaken h.untouched (fun _ => Or.inl),h.stored,fun _ h => by omega⟩
  let t1 := op92800009 u
  let t2 := opf90002a9 t1
  let t3 := opf90006a9 t2
  let t4 := opf9000abf t3
  let t5 := opf9000ebf t4
  let t6 := opf90012bf t5
  have out0 : reg t1 21 = p.list := h.output
  have a0 : reg t1 21+0 = plus p.list (8*0) := by rw [out0];rfl
  have w0 : t1.mem.canWrite (reg t1 21+0) 8 = true := by
    rw [a0]
    exact (MemoryFrame.writeable f0.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 0) (by decide)))
  have f1 : Filling .linux p s t2.mem 1 :=
    Filling.push g f0 (by decide) a0 (v := (-1)) (by decide)
  have out1 : reg t2 21 = p.list := h.output
  have a1 : reg t2 21+8 = plus p.list (8*1) := by rw [out1];rfl
  have w1 : t2.mem.canWrite (reg t2 21+8) 8 = true := by
    rw [a1]
    exact (MemoryFrame.writeable f1.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 1) (by decide)))
  have f2 : Filling .linux p s t3.mem 2 :=
    Filling.push g f1 (by decide) a1 (v := (-1)) (by decide)
  have out2 : reg t3 21 = p.list := h.output
  have a2 : reg t3 21+16 = plus p.list (8*2) := by rw [out2];rfl
  have w2 : t3.mem.canWrite (reg t3 21+16) 8 = true := by
    rw [a2]
    exact (MemoryFrame.writeable f2.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 2) (by decide)))
  have f3 : Filling .linux p s t4.mem 3 :=
    Filling.push g f2 (by decide) a2 (v := 0) (by decide)
  have out3 : reg t4 21 = p.list := h.output
  have a3 : reg t4 21+24 = plus p.list (8*3) := by rw [out3];rfl
  have w3 : t4.mem.canWrite (reg t4 21+24) 8 = true := by
    rw [a3]
    exact (MemoryFrame.writeable f3.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 3) (by decide)))
  have f4 : Filling .linux p s t5.mem 4 :=
    Filling.push g f3 (by decide) a3 (v := 0) (by decide)
  have out4 : reg t5 21 = p.list := h.output
  have a4 : reg t5 21+32 = plus p.list (8*4) := by rw [out4];rfl
  have w4 : t5.mem.canWrite (reg t5 21+32) 8 = true := by
    rw [a4]
    exact (MemoryFrame.writeable f4.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 4) (by decide)))
  have f5 : Filling .linux p s t6.mem 5 :=
    Filling.push g f4 (by decide) a4 (v := 0) (by decide)
  have pc0 : u.pc = plus p.entry 56 := h.here
  have ev0 : observe u (.moveWide .W64 .MOVN (.gpr 9) 0 0) = ⟨plus p.entry 56,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have pc1 : t1.pc = plus p.entry 60 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) = ⟨plus p.entry 60,4,Operand.data .bind .linuxArm p (.store 0 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out0
  have pc2 : t2.pc = plus p.entry 64 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.str .X64 (.gpr 9) (.Offset (.gpr 21) 8)) = ⟨plus p.entry 64,4,Operand.data .bind .linuxArm p (.store 8 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out1
  have pc3 : t3.pc = plus p.entry 68 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.str .X64 .xzr (.Offset (.gpr 21) 16)) = ⟨plus p.entry 68,4,Operand.data .bind .linuxArm p (.store 16 8)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out2
  have pc4 : t4.pc = plus p.entry 72 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.str .X64 .xzr (.Offset (.gpr 21) 24)) = ⟨plus p.entry 72,4,Operand.data .bind .linuxArm p (.store 24 8)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out3
  have pc5 : t5.pc = plus p.entry 76 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.str .X64 .xzr (.Offset (.gpr 21) 32)) = ⟨plus p.entry 76,4,Operand.data .bind .linuxArm p (.store 32 8)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out4
  have loc : t6.pc = plus p.entry 80 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  refine ⟨t6,?_,⟨f5.broad,f5.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.ctx,h.input,h.output,f5⟩
  refine congrStep (bodyStep (t := u) e f0.broad ⟨14,by decide⟩
    (.moveWide .W64 .MOVN (.gpr 9) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op92800009_eq _ u]
  refine congrStep (bodyStep (t := t1) e f0.broad ⟨15,by decide⟩
    (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
  rw [opf90002a9_eq _ t1 w0]
  refine congrStep (bodyStep (t := t2) e f1.broad ⟨16,by decide⟩
    (.str .X64 (.gpr 9) (.Offset (.gpr 21) 8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
  rw [opf90006a9_eq _ t2 w1]
  refine congrStep (bodyStep (t := t3) e f2.broad ⟨17,by decide⟩
    (.str .X64 .xzr (.Offset (.gpr 21) 16)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
  rw [opf9000abf_eq _ t3 w2]
  refine congrStep (bodyStep (t := t4) e f3.broad ⟨18,by decide⟩
    (.str .X64 .xzr (.Offset (.gpr 21) 24)) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
  rw [opf9000ebf_eq _ t4 w3]
  refine congrStep (bodyStep (t := t5) e f4.broad ⟨19,by decide⟩
    (.str .X64 .xzr (.Offset (.gpr 21) 32)) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
  rw [opf90012bf_eq _ t5 w4]
  exact .nil _

theorem clear_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Begun .macos p s u 56) :
    ∃ t, Segment (engine .macos p env) p.ret u (initializePlan p .macosArm) t ∧
      Cleared .macos p s t 80 := by
  have g := e.geometry
  have f0 : Filling .macos p s u.mem 0 :=
    ⟨MemoryFrame.weaken h.untouched (fun _ => Or.inl),h.stored,fun _ h => by omega⟩
  let t1 := op92800009 u
  let t2 := opf90002a9 t1
  let t3 := opf90006a9 t2
  let t4 := opf9000abf t3
  let t5 := opf9000ebf t4
  let t6 := opf90012bf t5
  have out0 : reg t1 21 = p.list := h.output
  have a0 : reg t1 21+0 = plus p.list (8*0) := by rw [out0];rfl
  have w0 : t1.mem.canWrite (reg t1 21+0) 8 = true := by
    rw [a0]
    exact (MemoryFrame.writeable f0.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 0) (by decide)))
  have f1 : Filling .macos p s t2.mem 1 :=
    Filling.push g f0 (by decide) a0 (v := (-1)) (by decide)
  have out1 : reg t2 21 = p.list := h.output
  have a1 : reg t2 21+8 = plus p.list (8*1) := by rw [out1];rfl
  have w1 : t2.mem.canWrite (reg t2 21+8) 8 = true := by
    rw [a1]
    exact (MemoryFrame.writeable f1.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 1) (by decide)))
  have f2 : Filling .macos p s t3.mem 2 :=
    Filling.push g f1 (by decide) a1 (v := (-1)) (by decide)
  have out2 : reg t3 21 = p.list := h.output
  have a2 : reg t3 21+16 = plus p.list (8*2) := by rw [out2];rfl
  have w2 : t3.mem.canWrite (reg t3 21+16) 8 = true := by
    rw [a2]
    exact (MemoryFrame.writeable f2.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 2) (by decide)))
  have f3 : Filling .macos p s t4.mem 3 :=
    Filling.push g f2 (by decide) a2 (v := 0) (by decide)
  have out3 : reg t4 21 = p.list := h.output
  have a3 : reg t4 21+24 = plus p.list (8*3) := by rw [out3];rfl
  have w3 : t4.mem.canWrite (reg t4 21+24) 8 = true := by
    rw [a3]
    exact (MemoryFrame.writeable f3.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 3) (by decide)))
  have f4 : Filling .macos p s t5.mem 4 :=
    Filling.push g f3 (by decide) a3 (v := 0) (by decide)
  have out4 : reg t5 21 = p.list := h.output
  have a4 : reg t5 21+32 = plus p.list (8*4) := by rw [out4];rfl
  have w4 : t5.mem.canWrite (reg t5 21+32) 8 = true := by
    rw [a4]
    exact (MemoryFrame.writeable f4.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 4) (by decide)))
  have f5 : Filling .macos p s t6.mem 5 :=
    Filling.push g f4 (by decide) a4 (v := 0) (by decide)
  have pc0 : u.pc = plus p.entry 56 := h.here
  have ev0 : observe u (.moveWide .W64 .MOVN (.gpr 9) 0 0) = ⟨plus p.entry 56,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have pc1 : t1.pc = plus p.entry 60 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) = ⟨plus p.entry 60,4,Operand.data .bind .macosArm p (.store 0 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out0
  have pc2 : t2.pc = plus p.entry 64 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.str .X64 (.gpr 9) (.Offset (.gpr 21) 8)) = ⟨plus p.entry 64,4,Operand.data .bind .macosArm p (.store 8 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out1
  have pc3 : t3.pc = plus p.entry 68 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.str .X64 .xzr (.Offset (.gpr 21) 16)) = ⟨plus p.entry 68,4,Operand.data .bind .macosArm p (.store 16 8)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out2
  have pc4 : t4.pc = plus p.entry 72 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.str .X64 .xzr (.Offset (.gpr 21) 24)) = ⟨plus p.entry 72,4,Operand.data .bind .macosArm p (.store 24 8)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out3
  have pc5 : t5.pc = plus p.entry 76 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.str .X64 .xzr (.Offset (.gpr 21) 32)) = ⟨plus p.entry 76,4,Operand.data .bind .macosArm p (.store 32 8)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out4
  have loc : t6.pc = plus p.entry 80 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  refine ⟨t6,?_,⟨f5.broad,f5.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.ctx,h.input,h.output,f5⟩
  refine congrStep (bodyStep (t := u) e f0.broad ⟨14,by decide⟩
    (.moveWide .W64 .MOVN (.gpr 9) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op92800009_eq _ u]
  refine congrStep (bodyStep (t := t1) e f0.broad ⟨15,by decide⟩
    (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
  rw [opf90002a9_eq _ t1 w0]
  refine congrStep (bodyStep (t := t2) e f1.broad ⟨16,by decide⟩
    (.str .X64 (.gpr 9) (.Offset (.gpr 21) 8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
  rw [opf90006a9_eq _ t2 w1]
  refine congrStep (bodyStep (t := t3) e f2.broad ⟨17,by decide⟩
    (.str .X64 .xzr (.Offset (.gpr 21) 16)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
  rw [opf9000abf_eq _ t3 w2]
  refine congrStep (bodyStep (t := t4) e f3.broad ⟨18,by decide⟩
    (.str .X64 .xzr (.Offset (.gpr 21) 24)) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
  rw [opf9000ebf_eq _ t4 w3]
  refine congrStep (bodyStep (t := t5) e f4.broad ⟨19,by decide⟩
    (.str .X64 .xzr (.Offset (.gpr 21) 32)) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
  rw [opf90012bf_eq _ t5 w4]
  exact .nil _

theorem clear_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Begun .windows p s u 56) :
    ∃ t, Segment (engine .windows p env) p.ret u (initializePlan p .windowsArm) t ∧
      Cleared .windows p s t 80 := by
  have g := e.geometry
  have f0 : Filling .windows p s u.mem 0 :=
    ⟨MemoryFrame.weaken h.untouched (fun _ => Or.inl),h.stored,fun _ h => by omega⟩
  let t1 := op92800009 u
  let t2 := opf90002a9 t1
  let t3 := opf90006a9 t2
  let t4 := opf9000abf t3
  let t5 := opf9000ebf t4
  let t6 := opf90012bf t5
  have out0 : reg t1 21 = p.list := h.output
  have a0 : reg t1 21+0 = plus p.list (8*0) := by rw [out0];rfl
  have w0 : t1.mem.canWrite (reg t1 21+0) 8 = true := by
    rw [a0]
    exact (MemoryFrame.writeable f0.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 0) (by decide)))
  have f1 : Filling .windows p s t2.mem 1 :=
    Filling.push g f0 (by decide) a0 (v := (-1)) (by decide)
  have out1 : reg t2 21 = p.list := h.output
  have a1 : reg t2 21+8 = plus p.list (8*1) := by rw [out1];rfl
  have w1 : t2.mem.canWrite (reg t2 21+8) 8 = true := by
    rw [a1]
    exact (MemoryFrame.writeable f1.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 1) (by decide)))
  have f2 : Filling .windows p s t3.mem 2 :=
    Filling.push g f1 (by decide) a1 (v := (-1)) (by decide)
  have out2 : reg t3 21 = p.list := h.output
  have a2 : reg t3 21+16 = plus p.list (8*2) := by rw [out2];rfl
  have w2 : t3.mem.canWrite (reg t3 21+16) 8 = true := by
    rw [a2]
    exact (MemoryFrame.writeable f2.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 2) (by decide)))
  have f3 : Filling .windows p s t4.mem 3 :=
    Filling.push g f2 (by decide) a2 (v := 0) (by decide)
  have out3 : reg t4 21 = p.list := h.output
  have a3 : reg t4 21+24 = plus p.list (8*3) := by rw [out3];rfl
  have w3 : t4.mem.canWrite (reg t4 21+24) 8 = true := by
    rw [a3]
    exact (MemoryFrame.writeable f3.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 3) (by decide)))
  have f4 : Filling .windows p s t5.mem 4 :=
    Filling.push g f3 (by decide) a3 (v := 0) (by decide)
  have out4 : reg t5 21 = p.list := h.output
  have a4 : reg t5 21+32 = plus p.list (8*4) := by rw [out4];rfl
  have w4 : t5.mem.canWrite (reg t5 21+32) 8 = true := by
    rw [a4]
    exact (MemoryFrame.writeable f4.frame _ _).trans
      (e.listWrite _ _ (reportRoom g (n := 4) (by decide)))
  have f5 : Filling .windows p s t6.mem 5 :=
    Filling.push g f4 (by decide) a4 (v := 0) (by decide)
  have pc0 : u.pc = plus p.entry 56 := h.here
  have ev0 : observe u (.moveWide .W64 .MOVN (.gpr 9) 0 0) = ⟨plus p.entry 56,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have pc1 : t1.pc = plus p.entry 60 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) = ⟨plus p.entry 60,4,Operand.data .bind .windowsArm p (.store 0 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out0
  have pc2 : t2.pc = plus p.entry 64 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.str .X64 (.gpr 9) (.Offset (.gpr 21) 8)) = ⟨plus p.entry 64,4,Operand.data .bind .windowsArm p (.store 8 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out1
  have pc3 : t3.pc = plus p.entry 68 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.str .X64 .xzr (.Offset (.gpr 21) 16)) = ⟨plus p.entry 68,4,Operand.data .bind .windowsArm p (.store 16 8)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out2
  have pc4 : t4.pc = plus p.entry 72 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.str .X64 .xzr (.Offset (.gpr 21) 24)) = ⟨plus p.entry 72,4,Operand.data .bind .windowsArm p (.store 24 8)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out3
  have pc5 : t5.pc = plus p.entry 76 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.str .X64 .xzr (.Offset (.gpr 21) 32)) = ⟨plus p.entry 76,4,Operand.data .bind .windowsArm p (.store 32 8)⟩ := by
    simp [observe,pc5,Operand.data,State.readReg64,MemWidth.bytes,plus] <;> exact out4
  have loc : t6.pc = plus p.entry 80 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  refine ⟨t6,?_,⟨f5.broad,f5.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.ctx,h.input,h.output,f5⟩
  refine congrStep (bodyStep (t := u) e f0.broad ⟨14,by decide⟩
    (.moveWide .W64 .MOVN (.gpr 9) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [op92800009_eq _ u]
  refine congrStep (bodyStep (t := t1) e f0.broad ⟨15,by decide⟩
    (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
  rw [opf90002a9_eq _ t1 w0]
  refine congrStep (bodyStep (t := t2) e f1.broad ⟨16,by decide⟩
    (.str .X64 (.gpr 9) (.Offset (.gpr 21) 8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
  rw [opf90006a9_eq _ t2 w1]
  refine congrStep (bodyStep (t := t3) e f2.broad ⟨17,by decide⟩
    (.str .X64 .xzr (.Offset (.gpr 21) 16)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
  rw [opf9000abf_eq _ t3 w2]
  refine congrStep (bodyStep (t := t4) e f3.broad ⟨18,by decide⟩
    (.str .X64 .xzr (.Offset (.gpr 21) 24)) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
  rw [opf9000ebf_eq _ t4 w3]
  refine congrStep (bodyStep (t := t5) e f4.broad ⟨19,by decide⟩
    (.str .X64 .xzr (.Offset (.gpr 21) 32)) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
  rw [opf90012bf_eq _ t5 w4]
  exact .nil _

end Quic.ShellUDP.Bind.ARM64.BindProof
