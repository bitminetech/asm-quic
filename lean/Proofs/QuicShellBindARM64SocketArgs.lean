import Proofs.QuicShellBindARM64Kernel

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


open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {loc : Nat} {q : Query}

theorem familyRoom (g : Geometry .bind (profile os) p) :
    inside p.request p.input 8 := by
  have hit := inside_offset g.request (d := 0) (w := 8)
    (show 0+8 ≤ 32 by decide) (by decide)
  simpa [Key.request,plus] using hit

theorem familyAt (g : Geometry .bind (profile os) p)
    (input : Inputs (platform (profile os)) ((model os).reader s) p w)
    (broad : Frame os p s.mem u.mem) :
    u.mem.read64 (p.input+0) = BitVec.ofNat 64 w.address.family.portableCode := by
  simp only [show p.input + 0 = p.input by simp]
  refine (MemoryFrame.read64 broad _ ?_).trans (Option.some.inj input.family)
  intro j hj hit
  apply (g.requestApart _ (offset_in g.request (familyRoom g) hj)).1
  exact hit.imp_left Or.inl

theorem socketArgs_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (h : Positioned .linux p s u 80 r d) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxArm p 80 4 (.request 0 8),cpu .bind .linuxArm p 84 4 .none,cpu .bind .linuxArm p 88 4 .none,cpu .bind .linuxArm p 92 4 .none,cpu .bind .linuxArm p 96 4 .none,cpu .bind .linuxArm p 100 4 .none,cpu .bind .linuxArm p 104 4 .none,cpu .bind .linuxArm p 108 4 .none,cpu .bind .linuxArm p 112 4 .none] t ∧
      Positioned .linux p s t 116 r d ∧
      Arguments .linuxArm p .kernel (args t) t.mem.read8 (t.mem.readSized .W32 false)
        (.provider (ShellBind.socket .linux w.address.family)) := by
  have value := familyAt (os := .linux) (u := u) (s := s) e.geometry input h.broad
  have ptr := h.input
  have grant : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [ptr,show p.input + 0 = p.input by simp]
    exact h.broad.readable _ _ (e.inputRead _ _ (familyRoom e.geometry))
  let t1 := opf9400289 u
  have pc0 : u.pc = plus p.entry 80 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) = ⟨plus p.entry 80,4,Operand.data .bind .linuxArm p (.request 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 20#5 = p.input from ptr,plus]
  let t2 := opd2800040 t1
  have pc1 : t1.pc = plus p.entry 84 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 0) 2 0) = ⟨plus p.entry 84,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf100193f t2
  have pc2 : t2.pc = plus p.entry 88 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false) = ⟨plus p.entry 88,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opd280014a t3
  have pc3 : t3.pc = plus p.entry 92 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.moveWide .W64 .MOVZ (.gpr 10) 10 0) = ⟨plus p.entry 92,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op9a800140 t4
  have pc4 : t4.pc = plus p.entry 96 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.condSelect .W64 .CSEL (.gpr 0) (.gpr 10) (.gpr 0) .EQ) = ⟨plus p.entry 96,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opd2810041 t5
  have pc5 : t5.pc = plus p.entry 100 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.moveWide .W64 .MOVZ (.gpr 1) 2050 0) = ⟨plus p.entry 100,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := opb26d0021 t6
  have pc6 : t6.pc = plus p.entry 104 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.logicalImm .W64 .ORR (.gpr 1) (.gpr 1) 524288) = ⟨plus p.entry 104,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  let t8 := opd2800002 t7
  have pc7 : t7.pc = plus p.entry 108 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have ev7 : observe t7 (.moveWide .W64 .MOVZ (.gpr 2) 0 0) = ⟨plus p.entry 108,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  let t9 := opd28018c8 t8
  have pc8 : t8.pc = plus p.entry 112 := by
    change t7.pc+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have ev8 : observe t8 (.moveWide .W64 .MOVZ (.gpr 8) 198 0) = ⟨plus p.entry 112,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc8,Operand.data]
  have loc : t9.pc = plus p.entry 116 := by
    change t8.pc+4 = _
    rw [pc8];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 80 4 (.request 0 8),cpu .bind .linuxArm p 84 4 .none,cpu .bind .linuxArm p 88 4 .none,cpu .bind .linuxArm p 92 4 .none,cpu .bind .linuxArm p 96 4 .none,cpu .bind .linuxArm p 100 4 .none,cpu .bind .linuxArm p 104 4 .none,cpu .bind .linuxArm p 108 4 .none,cpu .bind .linuxArm p 112 4 .none] t9 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨20,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400289_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨21,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 2 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2800040_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨22,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf100193f_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨23,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 10 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opd280014a_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨24,by decide⟩
      (.condSelect .W64 .CSEL (.gpr 0) (.gpr 10) (.gpr 0) .EQ) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op9a800140_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨25,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 1) 2050 0) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [opd2810041_eq _ t5]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨26,by decide⟩
      (.logicalImm .W64 .ORR (.gpr 1) (.gpr 1) 524288) (by rfl) pc6 h.live (by intro h;cases h) ?_) ev6
    rw [opb26d0021_eq _ t6]
    refine congrStep (bodyStep (t := t7) e h.broad ⟨27,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 2) 0 0) (by rfl) pc7 h.live (by intro h;cases h) ?_) ev7
    rw [opd2800002_eq _ t7]
    refine congrStep (bodyStep (t := t8) e h.broad ⟨28,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 198 0) (by rfl) pc8 h.live (by intro h;cases h) ?_) ev8
    rw [opd28018c8_eq _ t8]
    exact .nil _
  have domain : reg t9 0 =
      BitVec.ofNat 64 (ShellSockaddr.nativeFamily .linux w.address.family) := by
    change (if ConditionHolds .EQ
        (AddWithCarry64 (u.mem.read64 (reg u 20+0)) (~~~6#64) true).2 then
          (10 : Word) else 2) = _
    rw [ptr,value]
    cases w.address.family <;> decide
  exact ⟨t9,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,⟨rfl,rfl⟩,domain,(show 2050#64 ||| 524288#64 = 526338 by decide),rfl⟩

theorem socketArgs_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (h : Positioned .macos p s u 80 r d) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosArm p 80 4 (.request 0 8),cpu .bind .macosArm p 84 4 .none,cpu .bind .macosArm p 88 4 .none,cpu .bind .macosArm p 92 4 .none,cpu .bind .macosArm p 96 4 .none,cpu .bind .macosArm p 100 4 .none,cpu .bind .macosArm p 104 4 .none] t ∧
      Positioned .macos p s t 108 r d ∧
      Arguments .macosArm p (.api 0) (args t) t.mem.read8 (t.mem.readSized .W32 false)
        (.provider (ShellBind.socket .macos w.address.family)) := by
  have value := familyAt (os := .macos) (u := u) (s := s) e.geometry input h.broad
  have ptr := h.input
  have grant : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [ptr,show p.input + 0 = p.input by simp]
    exact h.broad.readable _ _ (e.inputRead _ _ (familyRoom e.geometry))
  let t1 := opf9400289 u
  have pc0 : u.pc = plus p.entry 80 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) = ⟨plus p.entry 80,4,Operand.data .bind .macosArm p (.request 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 20#5 = p.input from ptr,plus]
  let t2 := op52800040 t1
  have pc1 : t1.pc = plus p.entry 84 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVZ (.gpr 0) 2 0) = ⟨plus p.entry 84,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf100193f t2
  have pc2 : t2.pc = plus p.entry 88 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false) = ⟨plus p.entry 88,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op528003ca t3
  have pc3 : t3.pc = plus p.entry 92 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.moveWide .W32 .MOVZ (.gpr 10) 30 0) = ⟨plus p.entry 92,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op1a800140 t4
  have pc4 : t4.pc = plus p.entry 96 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.condSelect .W32 .CSEL (.gpr 0) (.gpr 10) (.gpr 0) .EQ) = ⟨plus p.entry 96,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op52800041 t5
  have pc5 : t5.pc = plus p.entry 100 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.moveWide .W32 .MOVZ (.gpr 1) 2 0) = ⟨plus p.entry 100,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := op52800002 t6
  have pc6 : t6.pc = plus p.entry 104 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.moveWide .W32 .MOVZ (.gpr 2) 0 0) = ⟨plus p.entry 104,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  have loc : t7.pc = plus p.entry 108 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 80 4 (.request 0 8),cpu .bind .macosArm p 84 4 .none,cpu .bind .macosArm p 88 4 .none,cpu .bind .macosArm p 92 4 .none,cpu .bind .macosArm p 96 4 .none,cpu .bind .macosArm p 100 4 .none,cpu .bind .macosArm p 104 4 .none] t7 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨20,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400289_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨21,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 0) 2 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op52800040_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨22,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf100193f_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨23,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 10) 30 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op528003ca_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨24,by decide⟩
      (.condSelect .W32 .CSEL (.gpr 0) (.gpr 10) (.gpr 0) .EQ) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op1a800140_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨25,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 1) 2 0) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op52800041_eq _ t5]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨26,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 2) 0 0) (by rfl) pc6 h.live (by intro h;cases h) ?_) ev6
    rw [op52800002_eq _ t6]
    exact .nil _
  have domain : reg t7 0 =
      BitVec.ofNat 64 (ShellSockaddr.nativeFamily .macos w.address.family) := by
    change (if ConditionHolds .EQ
        (AddWithCarry64 (u.mem.read64 (reg u 20+0)) (~~~6#64) true).2 then
          (30 : Word) else 2) = _
    rw [ptr,value]
    cases w.address.family <;> decide
  exact ⟨t7,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,rfl,domain,rfl,rfl⟩

theorem socketArgs_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (h : Positioned .windows p s u 96 r d) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsArm p 96 4 (.request 0 8),cpu .bind .windowsArm p 100 4 .none,cpu .bind .windowsArm p 104 4 .none,cpu .bind .windowsArm p 108 4 .none,cpu .bind .windowsArm p 112 4 .none,cpu .bind .windowsArm p 116 4 .none,cpu .bind .windowsArm p 120 4 .none] t ∧
      Positioned .windows p s t 124 r d ∧
      Arguments .windowsArm p (.api 0) (args t) t.mem.read8 (t.mem.readSized .W32 false)
        (.provider (ShellBind.socket .windows w.address.family)) := by
  have value := familyAt (os := .windows) (u := u) (s := s) e.geometry input h.broad
  have ptr := h.input
  have grant : u.mem.canRead (reg u 20+0) 8 = true := by
    rw [ptr,show p.input + 0 = p.input by simp]
    exact h.broad.readable _ _ (e.inputRead _ _ (familyRoom e.geometry))
  let t1 := opf9400289 u
  have pc0 : u.pc = plus p.entry 96 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) = ⟨plus p.entry 96,4,Operand.data .bind .windowsArm p (.request 0 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 20#5 = p.input from ptr,plus]
  let t2 := op52800040 t1
  have pc1 : t1.pc = plus p.entry 100 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVZ (.gpr 0) 2 0) = ⟨plus p.entry 100,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf100193f t2
  have pc2 : t2.pc = plus p.entry 104 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false) = ⟨plus p.entry 104,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op528002ea t3
  have pc3 : t3.pc = plus p.entry 108 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.moveWide .W32 .MOVZ (.gpr 10) 23 0) = ⟨plus p.entry 108,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op1a800140 t4
  have pc4 : t4.pc = plus p.entry 112 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.condSelect .W32 .CSEL (.gpr 0) (.gpr 10) (.gpr 0) .EQ) = ⟨plus p.entry 112,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op52800041 t5
  have pc5 : t5.pc = plus p.entry 116 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.moveWide .W32 .MOVZ (.gpr 1) 2 0) = ⟨plus p.entry 116,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := op52800222 t6
  have pc6 : t6.pc = plus p.entry 120 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.moveWide .W32 .MOVZ (.gpr 2) 17 0) = ⟨plus p.entry 120,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  have loc : t7.pc = plus p.entry 124 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 96 4 (.request 0 8),cpu .bind .windowsArm p 100 4 .none,cpu .bind .windowsArm p 104 4 .none,cpu .bind .windowsArm p 108 4 .none,cpu .bind .windowsArm p 112 4 .none,cpu .bind .windowsArm p 116 4 .none,cpu .bind .windowsArm p 120 4 .none] t7 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨24,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400289_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨25,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 0) 2 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op52800040_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨26,by decide⟩
      (.addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf100193f_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨27,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 10) 23 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op528002ea_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨28,by decide⟩
      (.condSelect .W32 .CSEL (.gpr 0) (.gpr 10) (.gpr 0) .EQ) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op1a800140_eq _ t4]
    refine congrStep (bodyStep (t := t5) e h.broad ⟨29,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 1) 2 0) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op52800041_eq _ t5]
    refine congrStep (bodyStep (t := t6) e h.broad ⟨30,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 2) 17 0) (by rfl) pc6 h.live (by intro h;cases h) ?_) ev6
    rw [op52800222_eq _ t6]
    exact .nil _
  have domain : reg t7 0 =
      BitVec.ofNat 64 (ShellSockaddr.nativeFamily .windows w.address.family) := by
    change (if ConditionHolds .EQ
        (AddWithCarry64 (u.mem.read64 (reg u 20+0)) (~~~6#64) true).2 then
          (23 : Word) else 2) = _
    rw [ptr,value]
    cases w.address.family <;> decide
  exact ⟨t7,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,rfl,domain,rfl,rfl⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
