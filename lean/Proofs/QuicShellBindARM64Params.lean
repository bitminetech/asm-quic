import Proofs.QuicShellBindARM64Encode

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

open Quic.ShellSockaddr (nativeLength)
open Quic.ShellBind (Report)
variable {r : Report}

theorem args_attach_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Encoded .linux p s w r fd u) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxArm p 264 4 (.frame .read 128 8),cpu .bind .linuxArm p 268 4 .none,cpu .bind .linuxArm p 272 4 .none,cpu .bind .linuxArm p 276 4 .none] t ∧
      Positioned .linux p s t 280 r (some fd) ∧
      Arguments .linuxArm p .kernel (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (ShellBind.bind .linux fd w.address)) := by
  have g := e.geometry
  have sz := requestSize .linux w.address
  have sizes : (requestData .linux w.address).length = 16 ∨ (requestData .linux w.address).length = 28 := by
    rw [sz];cases w.address.family <;> decide
  have room : inside (p.stack .bind .linuxArm) (addr .linuxArm p) (requestData .linux w.address).length := by
    have fit := Bind.outputRoom g
    exact ⟨fit.1,Nat.le_trans (Nat.add_le_add_left (by omega) _) fit.2⟩
  have sp : u.sp = p.frame .bind .linuxArm := h.sp
  have ptr : u.sp+96 = addr .linuxArm p := by
    rw [sp];rfl
  have len : u.sp+128 = lenPtr .linuxArm p := by rw [sp];rfl
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canRead (u.sp+128) 8 = true := by
    rw [len];exact h.broad.readable _ _ (e.stackRead _ _ (Bind.lengthRoom g))
  let t1 := opf94043e2 u
  have pc0 : u.pc = plus p.entry 264 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 128)) = ⟨plus p.entry 264,4,Operand.data .bind .linuxArm p (.frame .read 128 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,sp,plus]
  let t2 := opaa1603e0 t1
  have pc1 : t1.pc = plus p.entry 268 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 268,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910183e1 t2
  have pc2 : t2.pc = plus p.entry 272 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 272,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opd2801908 t3
  have pc3 : t3.pc = plus p.entry 276 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.moveWide .W64 .MOVZ (.gpr 8) 200 0) = ⟨plus p.entry 276,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have loc : t4.pc = plus p.entry 280 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 264 4 (.frame .read 128 8),cpu .bind .linuxArm p 268 4 .none,cpu .bind .linuxArm p 272 4 .none,cpu .bind .linuxArm p 276 4 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨66,by decide⟩
      (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 128)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf94043e2_eq _ u align grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨67,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opaa1603e0_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨68,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910183e1_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨69,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 200 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opd2801908_eq _ t3]
    exact .nil _
  refine ⟨t4,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  refine ⟨⟨rfl,rfl⟩,h.handle fd rfl,ptr,?_,sizes,?_,?_⟩
  · change u.mem.read64 (u.sp+128) =
      BitVec.ofNat 64 (requestData .linux w.address).length
    rw [len,sz];exact h.size
  · change inside _ (u.sp+96) _
    rw [ptr];exact room
  · change reads u.mem.read8 (u.sp+96) (requestData .linux w.address)
    rw [ptr];exact h.dest

theorem args_name_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (w : Input) (h : Positioned .linux p s u 300 r (some fd))
    (value : intAt u.mem (lenPtr .linuxArm p) = 32) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxArm p 300 4 .none,cpu .bind .linuxArm p 304 4 .none,cpu .bind .linuxArm p 308 4 .none,cpu .bind .linuxArm p 312 4 .none] t ∧
      Positioned .linux p s t 316 r (some fd) ∧
      Arguments .linuxArm p .kernel (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (.name fd w.address.family 32)) := by
  have g := e.geometry
  have sp : u.sp = p.frame .bind .linuxArm := h.sp
  have ptr : u.sp+96 = addr .linuxArm p := by
    rw [sp];rfl
  have len : u.sp+128 = lenPtr .linuxArm p := by rw [sp];rfl
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 300 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 300,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op910183e1 t1
  have pc1 : t1.pc = plus p.entry 304 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 304,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910203e2 t2
  have pc2 : t2.pc = plus p.entry 308 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) = ⟨plus p.entry 308,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opd2801988 t3
  have pc3 : t3.pc = plus p.entry 312 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.moveWide .W64 .MOVZ (.gpr 8) 204 0) = ⟨plus p.entry 312,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have loc : t4.pc = plus p.entry 316 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 300 4 .none,cpu .bind .linuxArm p 304 4 .none,cpu .bind .linuxArm p 308 4 .none,cpu .bind .linuxArm p 312 4 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨75,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨76,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨77,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910203e2_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨78,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 8) 204 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opd2801988_eq _ t3]
    exact .nil _
  refine ⟨t4,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  refine ⟨⟨rfl,rfl⟩,h.handle fd rfl,ptr,len,rfl,?_,?_,?_⟩
  · change intAt u.mem (u.sp+128) = 32
    rw [len];exact value
  · change inside _ (u.sp+96) _
    rw [ptr];exact Bind.outputRoom g
  · change inside _ (u.sp+128) _
    rw [len];exact g.room 128 4 (by decide) (by decide)


theorem args_attach_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Encoded .macos p s w r fd u) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosArm p 328 4 (.frame .read 128 8),cpu .bind .macosArm p 332 4 .none,cpu .bind .macosArm p 336 4 .none] t ∧
      Positioned .macos p s t 340 r (some fd) ∧
      Arguments .macosArm p (.api 2) (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (ShellBind.bind .macos fd w.address)) := by
  have g := e.geometry
  have sz := requestSize .macos w.address
  have sizes : (requestData .macos w.address).length = 16 ∨ (requestData .macos w.address).length = 28 := by
    rw [sz];cases w.address.family <;> decide
  have room : inside (p.stack .bind .macosArm) (addr .macosArm p) (requestData .macos w.address).length := by
    have fit := Bind.outputRoom g
    exact ⟨fit.1,Nat.le_trans (Nat.add_le_add_left (by omega) _) fit.2⟩
  have sp : u.sp = p.frame .bind .macosArm := h.sp
  have ptr : u.sp+96 = addr .macosArm p := by
    rw [sp];rfl
  have len : u.sp+128 = lenPtr .macosArm p := by rw [sp];rfl
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canRead (u.sp+128) 8 = true := by
    rw [len];exact h.broad.readable _ _ (e.stackRead _ _ (Bind.lengthRoom g))
  let t1 := opf94043e2 u
  have pc0 : u.pc = plus p.entry 328 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 128)) = ⟨plus p.entry 328,4,Operand.data .bind .macosArm p (.frame .read 128 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,sp,plus]
  let t2 := opaa1603e0 t1
  have pc1 : t1.pc = plus p.entry 332 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 332,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910183e1 t2
  have pc2 : t2.pc = plus p.entry 336 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 336,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 340 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 328 4 (.frame .read 128 8),cpu .bind .macosArm p 332 4 .none,cpu .bind .macosArm p 336 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨82,by decide⟩
      (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 128)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf94043e2_eq _ u align grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨83,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opaa1603e0_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨84,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910183e1_eq _ t2]
    exact .nil _
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  refine ⟨rfl,h.handle fd rfl,ptr,?_,sizes,?_,?_⟩
  · change u.mem.read64 (u.sp+128) =
      BitVec.ofNat 64 (requestData .macos w.address).length
    rw [len,sz];exact h.size
  · change inside _ (u.sp+96) _
    rw [ptr];exact room
  · change reads u.mem.read8 (u.sp+96) (requestData .macos w.address)
    rw [ptr];exact h.dest

theorem args_name_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (w : Input) (h : Positioned .macos p s u 356 r (some fd))
    (value : intAt u.mem (lenPtr .macosArm p) = 32) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosArm p 356 4 .none,cpu .bind .macosArm p 360 4 .none,cpu .bind .macosArm p 364 4 .none] t ∧
      Positioned .macos p s t 368 r (some fd) ∧
      Arguments .macosArm p (.api 3) (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (.name fd w.address.family 32)) := by
  have g := e.geometry
  have sp : u.sp = p.frame .bind .macosArm := h.sp
  have ptr : u.sp+96 = addr .macosArm p := by
    rw [sp];rfl
  have len : u.sp+128 = lenPtr .macosArm p := by rw [sp];rfl
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 356 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 356,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op910183e1 t1
  have pc1 : t1.pc = plus p.entry 360 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 360,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910203e2 t2
  have pc2 : t2.pc = plus p.entry 364 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) = ⟨plus p.entry 364,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 368 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 356 4 .none,cpu .bind .macosArm p 360 4 .none,cpu .bind .macosArm p 364 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨89,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨90,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨91,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910203e2_eq _ t2]
    exact .nil _
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  refine ⟨rfl,h.handle fd rfl,ptr,len,rfl,?_,?_,?_⟩
  · change intAt u.mem (u.sp+128) = 32
    rw [len];exact value
  · change inside _ (u.sp+96) _
    rw [ptr];exact Bind.outputRoom g
  · change inside _ (u.sp+128) _
    rw [len];exact g.room 128 4 (by decide) (by decide)


theorem args_attach_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Encoded .windows p s w r fd u) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsArm p 308 4 (.frame .read 128 8),cpu .bind .windowsArm p 312 4 .none,cpu .bind .windowsArm p 316 4 .none] t ∧
      Positioned .windows p s t 320 r (some fd) ∧
      Arguments .windowsArm p (.api 2) (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (ShellBind.bind .windows fd w.address)) := by
  have g := e.geometry
  have sz := requestSize .windows w.address
  have sizes : (requestData .windows w.address).length = 16 ∨ (requestData .windows w.address).length = 28 := by
    rw [sz];cases w.address.family <;> decide
  have room : inside (p.stack .bind .windowsArm) (addr .windowsArm p) (requestData .windows w.address).length := by
    have fit := Bind.outputRoom g
    exact ⟨fit.1,Nat.le_trans (Nat.add_le_add_left (by omega) _) fit.2⟩
  have sp : u.sp = p.frame .bind .windowsArm := h.sp
  have ptr : u.sp+96 = addr .windowsArm p := by
    rw [sp];rfl
  have len : u.sp+128 = lenPtr .windowsArm p := by rw [sp];rfl
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canRead (u.sp+128) 8 = true := by
    rw [len];exact h.broad.readable _ _ (e.stackRead _ _ (Bind.lengthRoom g))
  let t1 := opf94043e2 u
  have pc0 : u.pc = plus p.entry 308 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 128)) = ⟨plus p.entry 308,4,Operand.data .bind .windowsArm p (.frame .read 128 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,sp,plus]
  let t2 := opaa1603e0 t1
  have pc1 : t1.pc = plus p.entry 312 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 312,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910183e1 t2
  have pc2 : t2.pc = plus p.entry 316 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 316,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 320 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 308 4 (.frame .read 128 8),cpu .bind .windowsArm p 312 4 .none,cpu .bind .windowsArm p 316 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨77,by decide⟩
      (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 128)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf94043e2_eq _ u align grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨78,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opaa1603e0_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨79,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910183e1_eq _ t2]
    exact .nil _
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  refine ⟨rfl,h.handle fd rfl,ptr,?_,sizes,?_,?_⟩
  · change u.mem.read64 (u.sp+128) =
      BitVec.ofNat 64 (requestData .windows w.address).length
    rw [len,sz];exact h.size
  · change inside _ (u.sp+96) _
    rw [ptr];exact room
  · change reads u.mem.read8 (u.sp+96) (requestData .windows w.address)
    rw [ptr];exact h.dest

theorem args_name_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (w : Input) (h : Positioned .windows p s u 336 r (some fd))
    (value : intAt u.mem (lenPtr .windowsArm p) = 32) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsArm p 336 4 .none,cpu .bind .windowsArm p 340 4 .none,cpu .bind .windowsArm p 344 4 .none] t ∧
      Positioned .windows p s t 348 r (some fd) ∧
      Arguments .windowsArm p (.api 3) (args t) t.mem.read8 (t.mem.readSized .W32 false) (.provider (.name fd w.address.family 32)) := by
  have g := e.geometry
  have sp : u.sp = p.frame .bind .windowsArm := h.sp
  have ptr : u.sp+96 = addr .windowsArm p := by
    rw [sp];rfl
  have len : u.sp+128 = lenPtr .windowsArm p := by rw [sp];rfl
  let t1 := opaa1603e0 u
  have pc0 : u.pc = plus p.entry 336 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) = ⟨plus p.entry 336,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op910183e1 t1
  have pc1 : t1.pc = plus p.entry 340 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 340,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910203e2 t2
  have pc2 : t2.pc = plus p.entry 344 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) = ⟨plus p.entry 344,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 348 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 336 4 .none,cpu .bind .windowsArm p 340 4 .none,cpu .bind .windowsArm p 344 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨84,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1603e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨85,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨86,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910203e2_eq _ t2]
    exact .nil _
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  refine ⟨rfl,h.handle fd rfl,ptr,len,rfl,?_,?_,?_⟩
  · change intAt u.mem (u.sp+128) = 32
    rw [len];exact value
  · change inside _ (u.sp+96) _
    rw [ptr];exact Bind.outputRoom g
  · change inside _ (u.sp+128) _
    rw [len];exact g.room 128 4 (by decide) (by decide)


end Quic.ShellUDP.Bind.ARM64.BindProof
