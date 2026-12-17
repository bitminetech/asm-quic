import Proofs.QuicShellBindX86Full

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

abbrev Private (os : OS) (p : Key) :=
  MemoryFrame (fun x => (p.stack .bind (profile os)).Contains x ∨ p.part.Contains x)

structure Filling (os : OS) (p : Key) (s : Cpu) (m : Mem) (k : Nat) : Prop where
  frame : Private os p s.mem m
  stored : Stored os p s m
  slots : ∀ j < k, m.readSize .q (plus p.list (8*j)) = if j < 2 then -1 else 0

theorem Filling.broad (h : Filling os p s m k) : Frame os p s.mem m :=
  MemoryFrame.weaken h.frame (fun _ a => a.imp_right Or.inl)

theorem reportRoom (g : Geometry .bind (profile os) p) (hn : n < 5) :
    inside p.part (plus p.list (8*n)) 8 :=
  inside_offset g.part (d := 8*n) (w := 8) (by change 8*n+8 ≤ 40;omega) (by decide)

theorem Filling.push (g : Geometry .bind (profile os) p) (h : Filling os p s m n)
    (hn : n < 5) {a v : Word} (address : a = plus p.list (8*n))
    (value : v = if n < 2 then -1 else 0) :
    Filling os p s (m.writeSize .q a v) (n+1) := by
  subst a v
  have f : MemoryFrame p.part.Contains m (m.writeSize .q (plus p.list (8*n))
      (if n < 2 then -1 else 0)) :=
    MemoryFrame.word _ _ _ (fun _ hj => offset_in g.part (reportRoom g hn) hj)
  refine ⟨MemoryFrame.trans h.frame (MemoryFrame.weaken f (fun _ => Or.inr)),?_,?_⟩
  · intro i hi
    refine (MemoryFrame.read64 f _ ?_).trans (h.stored i hi)
    intro j hj hit
    exact (g.listApart _ hit).1 (.inl (offset_in g.stackValid (cellRoom g hi) hj))
  intro i hi
  by_cases eq : i = n
  · subst i;exact Quic.DerIntGet.X86_64.readWordWrite _ _ _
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

structure Cleared (os : OS) (p : Key) (s t : Cpu) (loc : Nat) : Prop
    extends Stable os p s t where
  here : t.rip = plus p.entry loc
  ctx : t.regs.rbx = p.arg
  input : t.regs.rbp = p.input
  output : t.regs.r12 = p.list
  filled : Filling os p s t.mem 5

theorem clear_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Begun .linux p s u 39) :
    ∃ t, Segment (engine .linux p env) p.ret u (initializePlan p .linuxX86) t ∧
      Cleared .linux p s t 73 := by
  have g := e.geometry
  have f0 : Filling .linux p s u.mem 0 :=
    ⟨MemoryFrame.weaken h.untouched (fun _ => Or.inl),h.stored,fun _ h => by omega⟩
  let t1 := op49c70424ffffffff u
  let t2 := op49c7442408ffffffff t1
  let t3 := op31c0 t2
  let t4 := op4989442410 t3
  let t5 := op4989442418 t4
  let t6 := op4989442420 t5
  have out0 : u.regs.r12 = p.list := h.output
  have a0 : u.regs.r12+0 = plus p.list (8*0) := by rw [out0];rfl
  have f1 : Filling .linux p s t1.mem 1 :=
    Filling.push g f0 (by decide) a0 (v := (-1)) (by decide)
  have out1 : t1.regs.r12 = p.list := h.output
  have a1 : t1.regs.r12+8 = plus p.list (8*1) := by rw [out1];rfl
  have f2 : Filling .linux p s t2.mem 2 :=
    Filling.push g f1 (by decide) a1 (v := (-1)) (by decide)
  have out2 : t3.regs.r12 = p.list := h.output
  have a2 : t3.regs.r12+16 = plus p.list (8*2) := by rw [out2];rfl
  have f3 : Filling .linux p s t4.mem 3 :=
    Filling.push g f2 (by decide) a2 (v := 0) (by decide)
  have out3 : t4.regs.r12 = p.list := h.output
  have a3 : t4.regs.r12+24 = plus p.list (8*3) := by rw [out3];rfl
  have f4 : Filling .linux p s t5.mem 4 :=
    Filling.push g f3 (by decide) a3 (v := 0) (by decide)
  have out4 : t5.regs.r12 = p.list := h.output
  have a4 : t5.regs.r12+32 = plus p.list (8*4) := by rw [out4];rfl
  have f5 : Filling .linux p s t6.mem 5 :=
    Filling.push g f4 (by decide) a4 (v := 0) (by decide)
  have pc0 : u.rip = plus p.entry 39 := h.here
  have ev0 : observe u ⟨.mov .q (.mem {base := some .r12}) (.imm (-1)), 8⟩ = ⟨plus p.entry 39,8,Operand.data .bind .linuxX86 p (.store 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out0,plus]
  have pc1 : t1.rip = plus p.entry 47 := by
    change u.rip+8 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm (-1)), 9⟩ = ⟨plus p.entry 47,9,Operand.data .bind .linuxX86 p (.store 8 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out1,plus]
  have pc2 : t2.rip = plus p.entry 56 := by
    change t1.rip+9 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 56,2,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have pc3 : t3.rip = plus p.entry 58 := by
    change t2.rip+2 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩ = ⟨plus p.entry 58,5,Operand.data .bind .linuxX86 p (.store 16 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out2,plus]
  have pc4 : t4.rip = plus p.entry 63 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩ = ⟨plus p.entry 63,5,Operand.data .bind .linuxX86 p (.store 24 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out3,plus]
  have pc5 : t5.rip = plus p.entry 68 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.mov .q (.mem {base := some .r12, disp := 32}) (.reg .rax), 5⟩ = ⟨plus p.entry 68,5,Operand.data .bind .linuxX86 p (.store 32 8)⟩ := by
    simp [observe,pc5,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out4,plus]
  have loc : t6.rip = plus p.entry 73 := by
    change t5.rip+5 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  refine ⟨t6,?_,⟨f5.broad,f5.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.ctx,h.input,h.output,f5⟩
  refine congrStep (bodyStep (t := u) e f0.broad 39 8 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12}) (.imm (-1)), 8⟩ (by rfl) pc0 h.live ?_) ev0
  rw [op49c70424ffffffff_eq u h.live]
  refine congrStep (bodyStep (t := t1) e f1.broad 47 9 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm (-1)), 9⟩ (by rfl) pc1 h.live ?_) ev1
  rw [op49c7442408ffffffff_eq t1 h.live]
  refine congrStep (bodyStep (t := t2) e f2.broad 56 2 (by decide) (by decide) (by decide)
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc2 h.live ?_) ev2
  rw [op31c0_eq t2 h.live]
  refine congrStep (bodyStep (t := t3) e f2.broad 58 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩ (by rfl) pc3 h.live ?_) ev3
  rw [op4989442410_eq t3 h.live]
  refine congrStep (bodyStep (t := t4) e f3.broad 63 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩ (by rfl) pc4 h.live ?_) ev4
  rw [op4989442418_eq t4 h.live]
  refine congrStep (bodyStep (t := t5) e f4.broad 68 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 32}) (.reg .rax), 5⟩ (by rfl) pc5 h.live ?_) ev5
  rw [op4989442420_eq t5 h.live]
  exact .nil _

theorem clear_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Begun .macos p s u 39) :
    ∃ t, Segment (engine .macos p env) p.ret u (initializePlan p .macosX86) t ∧
      Cleared .macos p s t 73 := by
  have g := e.geometry
  have f0 : Filling .macos p s u.mem 0 :=
    ⟨MemoryFrame.weaken h.untouched (fun _ => Or.inl),h.stored,fun _ h => by omega⟩
  let t1 := op49c70424ffffffff u
  let t2 := op49c7442408ffffffff t1
  let t3 := op31c0 t2
  let t4 := op4989442410 t3
  let t5 := op4989442418 t4
  let t6 := op4989442420 t5
  have out0 : u.regs.r12 = p.list := h.output
  have a0 : u.regs.r12+0 = plus p.list (8*0) := by rw [out0];rfl
  have f1 : Filling .macos p s t1.mem 1 :=
    Filling.push g f0 (by decide) a0 (v := (-1)) (by decide)
  have out1 : t1.regs.r12 = p.list := h.output
  have a1 : t1.regs.r12+8 = plus p.list (8*1) := by rw [out1];rfl
  have f2 : Filling .macos p s t2.mem 2 :=
    Filling.push g f1 (by decide) a1 (v := (-1)) (by decide)
  have out2 : t3.regs.r12 = p.list := h.output
  have a2 : t3.regs.r12+16 = plus p.list (8*2) := by rw [out2];rfl
  have f3 : Filling .macos p s t4.mem 3 :=
    Filling.push g f2 (by decide) a2 (v := 0) (by decide)
  have out3 : t4.regs.r12 = p.list := h.output
  have a3 : t4.regs.r12+24 = plus p.list (8*3) := by rw [out3];rfl
  have f4 : Filling .macos p s t5.mem 4 :=
    Filling.push g f3 (by decide) a3 (v := 0) (by decide)
  have out4 : t5.regs.r12 = p.list := h.output
  have a4 : t5.regs.r12+32 = plus p.list (8*4) := by rw [out4];rfl
  have f5 : Filling .macos p s t6.mem 5 :=
    Filling.push g f4 (by decide) a4 (v := 0) (by decide)
  have pc0 : u.rip = plus p.entry 39 := h.here
  have ev0 : observe u ⟨.mov .q (.mem {base := some .r12}) (.imm (-1)), 8⟩ = ⟨plus p.entry 39,8,Operand.data .bind .macosX86 p (.store 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out0,plus]
  have pc1 : t1.rip = plus p.entry 47 := by
    change u.rip+8 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm (-1)), 9⟩ = ⟨plus p.entry 47,9,Operand.data .bind .macosX86 p (.store 8 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out1,plus]
  have pc2 : t2.rip = plus p.entry 56 := by
    change t1.rip+9 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 56,2,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have pc3 : t3.rip = plus p.entry 58 := by
    change t2.rip+2 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩ = ⟨plus p.entry 58,5,Operand.data .bind .macosX86 p (.store 16 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out2,plus]
  have pc4 : t4.rip = plus p.entry 63 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩ = ⟨plus p.entry 63,5,Operand.data .bind .macosX86 p (.store 24 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out3,plus]
  have pc5 : t5.rip = plus p.entry 68 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.mov .q (.mem {base := some .r12, disp := 32}) (.reg .rax), 5⟩ = ⟨plus p.entry 68,5,Operand.data .bind .macosX86 p (.store 32 8)⟩ := by
    simp [observe,pc5,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out4,plus]
  have loc : t6.rip = plus p.entry 73 := by
    change t5.rip+5 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  refine ⟨t6,?_,⟨f5.broad,f5.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.ctx,h.input,h.output,f5⟩
  refine congrStep (bodyStep (t := u) e f0.broad 39 8 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12}) (.imm (-1)), 8⟩ (by rfl) pc0 h.live ?_) ev0
  rw [op49c70424ffffffff_eq u h.live]
  refine congrStep (bodyStep (t := t1) e f1.broad 47 9 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm (-1)), 9⟩ (by rfl) pc1 h.live ?_) ev1
  rw [op49c7442408ffffffff_eq t1 h.live]
  refine congrStep (bodyStep (t := t2) e f2.broad 56 2 (by decide) (by decide) (by decide)
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc2 h.live ?_) ev2
  rw [op31c0_eq t2 h.live]
  refine congrStep (bodyStep (t := t3) e f2.broad 58 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩ (by rfl) pc3 h.live ?_) ev3
  rw [op4989442410_eq t3 h.live]
  refine congrStep (bodyStep (t := t4) e f3.broad 63 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩ (by rfl) pc4 h.live ?_) ev4
  rw [op4989442418_eq t4 h.live]
  refine congrStep (bodyStep (t := t5) e f4.broad 68 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 32}) (.reg .rax), 5⟩ (by rfl) pc5 h.live ?_) ev5
  rw [op4989442420_eq t5 h.live]
  exact .nil _

theorem clear_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Begun .windows p s u 39) :
    ∃ t, Segment (engine .windows p env) p.ret u (initializePlan p .windowsX86) t ∧
      Cleared .windows p s t 73 := by
  have g := e.geometry
  have f0 : Filling .windows p s u.mem 0 :=
    ⟨MemoryFrame.weaken h.untouched (fun _ => Or.inl),h.stored,fun _ h => by omega⟩
  let t1 := op49c70424ffffffff u
  let t2 := op49c7442408ffffffff t1
  let t3 := op31c0 t2
  let t4 := op4989442410 t3
  let t5 := op4989442418 t4
  let t6 := op4989442420 t5
  have out0 : u.regs.r12 = p.list := h.output
  have a0 : u.regs.r12+0 = plus p.list (8*0) := by rw [out0];rfl
  have f1 : Filling .windows p s t1.mem 1 :=
    Filling.push g f0 (by decide) a0 (v := (-1)) (by decide)
  have out1 : t1.regs.r12 = p.list := h.output
  have a1 : t1.regs.r12+8 = plus p.list (8*1) := by rw [out1];rfl
  have f2 : Filling .windows p s t2.mem 2 :=
    Filling.push g f1 (by decide) a1 (v := (-1)) (by decide)
  have out2 : t3.regs.r12 = p.list := h.output
  have a2 : t3.regs.r12+16 = plus p.list (8*2) := by rw [out2];rfl
  have f3 : Filling .windows p s t4.mem 3 :=
    Filling.push g f2 (by decide) a2 (v := 0) (by decide)
  have out3 : t4.regs.r12 = p.list := h.output
  have a3 : t4.regs.r12+24 = plus p.list (8*3) := by rw [out3];rfl
  have f4 : Filling .windows p s t5.mem 4 :=
    Filling.push g f3 (by decide) a3 (v := 0) (by decide)
  have out4 : t5.regs.r12 = p.list := h.output
  have a4 : t5.regs.r12+32 = plus p.list (8*4) := by rw [out4];rfl
  have f5 : Filling .windows p s t6.mem 5 :=
    Filling.push g f4 (by decide) a4 (v := 0) (by decide)
  have pc0 : u.rip = plus p.entry 39 := h.here
  have ev0 : observe u ⟨.mov .q (.mem {base := some .r12}) (.imm (-1)), 8⟩ = ⟨plus p.entry 39,8,Operand.data .bind .windowsX86 p (.store 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out0,plus]
  have pc1 : t1.rip = plus p.entry 47 := by
    change u.rip+8 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm (-1)), 9⟩ = ⟨plus p.entry 47,9,Operand.data .bind .windowsX86 p (.store 8 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out1,plus]
  have pc2 : t2.rip = plus p.entry 56 := by
    change t1.rip+9 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 56,2,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have pc3 : t3.rip = plus p.entry 58 := by
    change t2.rip+2 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩ = ⟨plus p.entry 58,5,Operand.data .bind .windowsX86 p (.store 16 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out2,plus]
  have pc4 : t4.rip = plus p.entry 63 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩ = ⟨plus p.entry 63,5,Operand.data .bind .windowsX86 p (.store 24 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out3,plus]
  have pc5 : t5.rip = plus p.entry 68 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.mov .q (.mem {base := some .r12, disp := 32}) (.reg .rax), 5⟩ = ⟨plus p.entry 68,5,Operand.data .bind .windowsX86 p (.store 32 8)⟩ := by
    simp [observe,pc5,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,out4,plus]
  have loc : t6.rip = plus p.entry 73 := by
    change t5.rip+5 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  refine ⟨t6,?_,⟨f5.broad,f5.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.ctx,h.input,h.output,f5⟩
  refine congrStep (bodyStep (t := u) e f0.broad 39 8 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12}) (.imm (-1)), 8⟩ (by rfl) pc0 h.live ?_) ev0
  rw [op49c70424ffffffff_eq u h.live]
  refine congrStep (bodyStep (t := t1) e f1.broad 47 9 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.imm (-1)), 9⟩ (by rfl) pc1 h.live ?_) ev1
  rw [op49c7442408ffffffff_eq t1 h.live]
  refine congrStep (bodyStep (t := t2) e f2.broad 56 2 (by decide) (by decide) (by decide)
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc2 h.live ?_) ev2
  rw [op31c0_eq t2 h.live]
  refine congrStep (bodyStep (t := t3) e f2.broad 58 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩ (by rfl) pc3 h.live ?_) ev3
  rw [op4989442410_eq t3 h.live]
  refine congrStep (bodyStep (t := t4) e f3.broad 63 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩ (by rfl) pc4 h.live ?_) ev4
  rw [op4989442418_eq t4 h.live]
  refine congrStep (bodyStep (t := t5) e f4.broad 68 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .r12, disp := 32}) (.reg .rax), 5⟩ (by rfl) pc5 h.live ?_) ev5
  rw [op4989442420_eq t5 h.live]
  exact .nil _

end Quic.ShellUDP.Bind.X86_64.BindProof
