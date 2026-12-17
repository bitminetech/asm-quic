import Proofs.QuicShellBindARM64Scratch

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
variable {r : Report} {d : Option Word}

theorem prime_only_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 144 r d) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxArm p 144 4 .none,cpu .bind .linuxArm p 148 4 (.frame .write 136 4)] t ∧
      Positioned .linux p s t 152 r d ∧
      intAt t.mem (optPtr .linuxArm p) = 1 := by
  have g := e.geometry
  have safe : Scratch .linux 136 4 := ⟨by decide,by decide⟩
  have address : u.sp+136 = optPtr .linuxArm p := by rw [h.sp];rfl
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canWrite (u.sp+136) 4 = true := by
    rw [h.sp]
    exact (h.broad.writeable _ _).trans (e.stackWrite _ _ (g.room 136 4 safe.fit (by decide)))
  let t1 := op52800029 u
  have pc0 : u.pc = plus p.entry 144 := h.here
  have ev0 : observe u (.moveWide .W32 .MOVZ (.gpr 9) 1 0) = ⟨plus p.entry 144,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb9008be9 t1
  have pc1 : t1.pc = plus p.entry 148 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .W32 (.gpr 9) (.Offset .sp 136)) = ⟨plus p.entry 148,4,Operand.data .bind .linuxArm p (.frame .write 136 4)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,show t1.sp = p.frame .bind .linuxArm from h.sp,plus]
  have loc : t2.pc = plus p.entry 152 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 144 4 .none,cpu .bind .linuxArm p 148 4 (.frame .write 136 4)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨36,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 9) 1 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op52800029_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨37,by decide⟩
      (.str .W32 (.gpr 9) (.Offset .sp 136)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opb9008be9_eq _ t1 align grant]
    exact .nil _
  have frame : MemoryFrame (transient .linux p) u.mem t2.mem := by
    have data : (reg t1 9).setWidth 32 = 1 := by
      rfl
    change MemoryFrame _ _ (u.mem.write32 (u.sp+136) ((reg t1 9).setWidth 32))
    rw [data,h.sp]
    exact intFrame g safe _ 1
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t2,run,⟨⟨broad,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  change intAt (u.mem.write32 (u.sp+136) ((reg t1 9).setWidth 32)) (u.sp+136) = _
  rw [intValue]
  rfl

theorem prime_recv_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 184 r d) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxArm p 184 4 .none,cpu .bind .linuxArm p 188 4 (.frame .write 136 4)] t ∧
      Positioned .linux p s t 192 r d ∧
      intAt t.mem (optPtr .linuxArm p) = 4194304 := by
  have g := e.geometry
  have safe : Scratch .linux 136 4 := ⟨by decide,by decide⟩
  have address : u.sp+136 = optPtr .linuxArm p := by rw [h.sp];rfl
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canWrite (u.sp+136) 4 = true := by
    rw [h.sp]
    exact (h.broad.writeable _ _).trans (e.stackWrite _ _ (g.room 136 4 safe.fit (by decide)))
  let t1 := op52a00809 u
  have pc0 : u.pc = plus p.entry 184 := h.here
  have ev0 : observe u (.moveWide .W32 .MOVZ (.gpr 9) 64 16) = ⟨plus p.entry 184,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb9008be9 t1
  have pc1 : t1.pc = plus p.entry 188 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .W32 (.gpr 9) (.Offset .sp 136)) = ⟨plus p.entry 188,4,Operand.data .bind .linuxArm p (.frame .write 136 4)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,show t1.sp = p.frame .bind .linuxArm from h.sp,plus]
  have loc : t2.pc = plus p.entry 192 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 184 4 .none,cpu .bind .linuxArm p 188 4 (.frame .write 136 4)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨46,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 9) 64 16) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op52a00809_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨47,by decide⟩
      (.str .W32 (.gpr 9) (.Offset .sp 136)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opb9008be9_eq _ t1 align grant]
    exact .nil _
  have frame : MemoryFrame (transient .linux p) u.mem t2.mem := by
    have data : (reg t1 9).setWidth 32 = 4194304 := by
      rfl
    change MemoryFrame _ _ (u.mem.write32 (u.sp+136) ((reg t1 9).setWidth 32))
    rw [data,h.sp]
    exact intFrame g safe _ 4194304
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t2,run,⟨⟨broad,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  change intAt (u.mem.write32 (u.sp+136) ((reg t1 9).setWidth 32)) (u.sp+136) = _
  rw [intValue]
  rfl

theorem prime_name_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 292 r d) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxArm p 292 4 .none,cpu .bind .linuxArm p 296 4 (.frame .write 128 4)] t ∧
      Positioned .linux p s t 300 r d ∧
      intAt t.mem (lenPtr .linuxArm p) = 32 := by
  have g := e.geometry
  have safe : Scratch .linux 128 4 := ⟨by decide,by decide⟩
  have address : u.sp+128 = lenPtr .linuxArm p := by rw [h.sp];rfl
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canWrite (u.sp+128) 4 = true := by
    rw [h.sp]
    exact (h.broad.writeable _ _).trans (e.stackWrite _ _ (g.room 128 4 safe.fit (by decide)))
  let t1 := opd2800409 u
  have pc0 : u.pc = plus p.entry 292 := h.here
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 9) 32 0) = ⟨plus p.entry 292,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb90083e9 t1
  have pc1 : t1.pc = plus p.entry 296 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .W32 (.gpr 9) (.Offset .sp 128)) = ⟨plus p.entry 296,4,Operand.data .bind .linuxArm p (.frame .write 128 4)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,show t1.sp = p.frame .bind .linuxArm from h.sp,plus]
  have loc : t2.pc = plus p.entry 300 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 292 4 .none,cpu .bind .linuxArm p 296 4 (.frame .write 128 4)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨73,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 9) 32 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800409_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨74,by decide⟩
      (.str .W32 (.gpr 9) (.Offset .sp 128)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opb90083e9_eq _ t1 align grant]
    exact .nil _
  have frame : MemoryFrame (transient .linux p) u.mem t2.mem := by
    have data : (reg t1 9).setWidth 32 = 32 := by
      rfl
    change MemoryFrame _ _ (u.mem.write32 (u.sp+128) ((reg t1 9).setWidth 32))
    rw [data,h.sp]
    exact intFrame g safe _ 32
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t2,run,⟨⟨broad,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  change intAt (u.mem.write32 (u.sp+128) ((reg t1 9).setWidth 32)) (u.sp+128) = _
  rw [intValue]
  rfl


theorem prime_only_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 216 r d) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 216 4 .none,cpu .bind .macosArm p 220 4 (.frame .write 136 4)] t ∧
      Positioned .macos p s t 224 r d ∧
      intAt t.mem (optPtr .macosArm p) = 1 := by
  have g := e.geometry
  have safe : Scratch .macos 136 4 := ⟨by decide,by decide⟩
  have address : u.sp+136 = optPtr .macosArm p := by rw [h.sp];rfl
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canWrite (u.sp+136) 4 = true := by
    rw [h.sp]
    exact (h.broad.writeable _ _).trans (e.stackWrite _ _ (g.room 136 4 safe.fit (by decide)))
  let t1 := op52800029 u
  have pc0 : u.pc = plus p.entry 216 := h.here
  have ev0 : observe u (.moveWide .W32 .MOVZ (.gpr 9) 1 0) = ⟨plus p.entry 216,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb9008be9 t1
  have pc1 : t1.pc = plus p.entry 220 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .W32 (.gpr 9) (.Offset .sp 136)) = ⟨plus p.entry 220,4,Operand.data .bind .macosArm p (.frame .write 136 4)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,show t1.sp = p.frame .bind .macosArm from h.sp,plus]
  have loc : t2.pc = plus p.entry 224 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 216 4 .none,cpu .bind .macosArm p 220 4 (.frame .write 136 4)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨54,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 9) 1 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op52800029_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨55,by decide⟩
      (.str .W32 (.gpr 9) (.Offset .sp 136)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opb9008be9_eq _ t1 align grant]
    exact .nil _
  have frame : MemoryFrame (transient .macos p) u.mem t2.mem := by
    have data : (reg t1 9).setWidth 32 = 1 := by
      rfl
    change MemoryFrame _ _ (u.mem.write32 (u.sp+136) ((reg t1 9).setWidth 32))
    rw [data,h.sp]
    exact intFrame g safe _ 1
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t2,run,⟨⟨broad,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  change intAt (u.mem.write32 (u.sp+136) ((reg t1 9).setWidth 32)) (u.sp+136) = _
  rw [intValue]
  rfl

theorem prime_recv_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 252 r d) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 252 4 .none,cpu .bind .macosArm p 256 4 .none,cpu .bind .macosArm p 260 4 (.frame .write 136 4)] t ∧
      Positioned .macos p s t 264 r d ∧
      intAt t.mem (optPtr .macosArm p) = 4194304 := by
  have g := e.geometry
  have safe : Scratch .macos 136 4 := ⟨by decide,by decide⟩
  have address : u.sp+136 = optPtr .macosArm p := by rw [h.sp];rfl
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canWrite (u.sp+136) 4 = true := by
    rw [h.sp]
    exact (h.broad.writeable _ _).trans (e.stackWrite _ _ (g.room 136 4 safe.fit (by decide)))
  let t1 := op52800009 u
  have pc0 : u.pc = plus p.entry 252 := h.here
  have ev0 : observe u (.moveWide .W32 .MOVZ (.gpr 9) 0 0) = ⟨plus p.entry 252,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op72a00809 t1
  have pc1 : t1.pc = plus p.entry 256 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVK (.gpr 9) 64 16) = ⟨plus p.entry 256,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opb9008be9 t2
  have pc2 : t2.pc = plus p.entry 260 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.str .W32 (.gpr 9) (.Offset .sp 136)) = ⟨plus p.entry 260,4,Operand.data .bind .macosArm p (.frame .write 136 4)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,show t2.sp = p.frame .bind .macosArm from h.sp,plus]
  have loc : t3.pc = plus p.entry 264 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 252 4 .none,cpu .bind .macosArm p 256 4 .none,cpu .bind .macosArm p 260 4 (.frame .write 136 4)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨63,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 9) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op52800009_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨64,by decide⟩
      (.moveWide .W32 .MOVK (.gpr 9) 64 16) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op72a00809_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨65,by decide⟩
      (.str .W32 (.gpr 9) (.Offset .sp 136)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opb9008be9_eq _ t2 align grant]
    exact .nil _
  have frame : MemoryFrame (transient .macos p) u.mem t3.mem := by
    have data : (reg t2 9).setWidth 32 = 4194304 := by
      change ((((0#32 &&& ~~~(65535#32 <<< 16)) ||| (64#32 <<< 16))).setWidth 64).setWidth 32 = _
      decide
    change MemoryFrame _ _ (u.mem.write32 (u.sp+136) ((reg t2 9).setWidth 32))
    rw [data,h.sp]
    exact intFrame g safe _ 4194304
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t3,run,⟨⟨broad,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  change intAt (u.mem.write32 (u.sp+136) ((reg t2 9).setWidth 32)) (u.sp+136) = _
  rw [intValue]
  change (((((0#32 &&& ~~~(65535#32 <<< 16)) ||| (64#32 <<< 16))).setWidth 64).setWidth 32).zeroExtend 64 = _
  decide

theorem prime_name_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 348 r d) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 348 4 .none,cpu .bind .macosArm p 352 4 (.frame .write 128 4)] t ∧
      Positioned .macos p s t 356 r d ∧
      intAt t.mem (lenPtr .macosArm p) = 32 := by
  have g := e.geometry
  have safe : Scratch .macos 128 4 := ⟨by decide,by decide⟩
  have address : u.sp+128 = lenPtr .macosArm p := by rw [h.sp];rfl
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canWrite (u.sp+128) 4 = true := by
    rw [h.sp]
    exact (h.broad.writeable _ _).trans (e.stackWrite _ _ (g.room 128 4 safe.fit (by decide)))
  let t1 := op52800409 u
  have pc0 : u.pc = plus p.entry 348 := h.here
  have ev0 : observe u (.moveWide .W32 .MOVZ (.gpr 9) 32 0) = ⟨plus p.entry 348,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb90083e9 t1
  have pc1 : t1.pc = plus p.entry 352 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .W32 (.gpr 9) (.Offset .sp 128)) = ⟨plus p.entry 352,4,Operand.data .bind .macosArm p (.frame .write 128 4)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,show t1.sp = p.frame .bind .macosArm from h.sp,plus]
  have loc : t2.pc = plus p.entry 356 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 348 4 .none,cpu .bind .macosArm p 352 4 (.frame .write 128 4)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨87,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 9) 32 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op52800409_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨88,by decide⟩
      (.str .W32 (.gpr 9) (.Offset .sp 128)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opb90083e9_eq _ t1 align grant]
    exact .nil _
  have frame : MemoryFrame (transient .macos p) u.mem t2.mem := by
    have data : (reg t1 9).setWidth 32 = 32 := by
      rfl
    change MemoryFrame _ _ (u.mem.write32 (u.sp+128) ((reg t1 9).setWidth 32))
    rw [data,h.sp]
    exact intFrame g safe _ 32
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t2,run,⟨⟨broad,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  change intAt (u.mem.write32 (u.sp+128) ((reg t1 9).setWidth 32)) (u.sp+128) = _
  rw [intValue]
  rfl


theorem prime_only_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 196 r d) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 196 4 .none,cpu .bind .windowsArm p 200 4 (.frame .write 136 4)] t ∧
      Positioned .windows p s t 204 r d ∧
      intAt t.mem (optPtr .windowsArm p) = 1 := by
  have g := e.geometry
  have safe : Scratch .windows 136 4 := ⟨by decide,by decide⟩
  have address : u.sp+136 = optPtr .windowsArm p := by rw [h.sp];rfl
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canWrite (u.sp+136) 4 = true := by
    rw [h.sp]
    exact (h.broad.writeable _ _).trans (e.stackWrite _ _ (g.room 136 4 safe.fit (by decide)))
  let t1 := op52800029 u
  have pc0 : u.pc = plus p.entry 196 := h.here
  have ev0 : observe u (.moveWide .W32 .MOVZ (.gpr 9) 1 0) = ⟨plus p.entry 196,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb9008be9 t1
  have pc1 : t1.pc = plus p.entry 200 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .W32 (.gpr 9) (.Offset .sp 136)) = ⟨plus p.entry 200,4,Operand.data .bind .windowsArm p (.frame .write 136 4)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,show t1.sp = p.frame .bind .windowsArm from h.sp,plus]
  have loc : t2.pc = plus p.entry 204 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 196 4 .none,cpu .bind .windowsArm p 200 4 (.frame .write 136 4)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨49,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 9) 1 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op52800029_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨50,by decide⟩
      (.str .W32 (.gpr 9) (.Offset .sp 136)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opb9008be9_eq _ t1 align grant]
    exact .nil _
  have frame : MemoryFrame (transient .windows p) u.mem t2.mem := by
    have data : (reg t1 9).setWidth 32 = 1 := by
      rfl
    change MemoryFrame _ _ (u.mem.write32 (u.sp+136) ((reg t1 9).setWidth 32))
    rw [data,h.sp]
    exact intFrame g safe _ 1
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t2,run,⟨⟨broad,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  change intAt (u.mem.write32 (u.sp+136) ((reg t1 9).setWidth 32)) (u.sp+136) = _
  rw [intValue]
  rfl

theorem prime_recv_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 232 r d) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 232 4 .none,cpu .bind .windowsArm p 236 4 .none,cpu .bind .windowsArm p 240 4 (.frame .write 136 4)] t ∧
      Positioned .windows p s t 244 r d ∧
      intAt t.mem (optPtr .windowsArm p) = 4194304 := by
  have g := e.geometry
  have safe : Scratch .windows 136 4 := ⟨by decide,by decide⟩
  have address : u.sp+136 = optPtr .windowsArm p := by rw [h.sp];rfl
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canWrite (u.sp+136) 4 = true := by
    rw [h.sp]
    exact (h.broad.writeable _ _).trans (e.stackWrite _ _ (g.room 136 4 safe.fit (by decide)))
  let t1 := op52800009 u
  have pc0 : u.pc = plus p.entry 232 := h.here
  have ev0 : observe u (.moveWide .W32 .MOVZ (.gpr 9) 0 0) = ⟨plus p.entry 232,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op72a00809 t1
  have pc1 : t1.pc = plus p.entry 236 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVK (.gpr 9) 64 16) = ⟨plus p.entry 236,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opb9008be9 t2
  have pc2 : t2.pc = plus p.entry 240 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.str .W32 (.gpr 9) (.Offset .sp 136)) = ⟨plus p.entry 240,4,Operand.data .bind .windowsArm p (.frame .write 136 4)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,show t2.sp = p.frame .bind .windowsArm from h.sp,plus]
  have loc : t3.pc = plus p.entry 244 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 232 4 .none,cpu .bind .windowsArm p 236 4 .none,cpu .bind .windowsArm p 240 4 (.frame .write 136 4)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨58,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 9) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op52800009_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨59,by decide⟩
      (.moveWide .W32 .MOVK (.gpr 9) 64 16) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op72a00809_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨60,by decide⟩
      (.str .W32 (.gpr 9) (.Offset .sp 136)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opb9008be9_eq _ t2 align grant]
    exact .nil _
  have frame : MemoryFrame (transient .windows p) u.mem t3.mem := by
    have data : (reg t2 9).setWidth 32 = 4194304 := by
      change ((((0#32 &&& ~~~(65535#32 <<< 16)) ||| (64#32 <<< 16))).setWidth 64).setWidth 32 = _
      decide
    change MemoryFrame _ _ (u.mem.write32 (u.sp+136) ((reg t2 9).setWidth 32))
    rw [data,h.sp]
    exact intFrame g safe _ 4194304
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t3,run,⟨⟨broad,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  change intAt (u.mem.write32 (u.sp+136) ((reg t2 9).setWidth 32)) (u.sp+136) = _
  rw [intValue]
  change (((((0#32 &&& ~~~(65535#32 <<< 16)) ||| (64#32 <<< 16))).setWidth 64).setWidth 32).zeroExtend 64 = _
  decide

theorem prime_name_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 328 r d) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 328 4 .none,cpu .bind .windowsArm p 332 4 (.frame .write 128 4)] t ∧
      Positioned .windows p s t 336 r d ∧
      intAt t.mem (lenPtr .windowsArm p) = 32 := by
  have g := e.geometry
  have safe : Scratch .windows 128 4 := ⟨by decide,by decide⟩
  have address : u.sp+128 = lenPtr .windowsArm p := by rw [h.sp];rfl
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canWrite (u.sp+128) 4 = true := by
    rw [h.sp]
    exact (h.broad.writeable _ _).trans (e.stackWrite _ _ (g.room 128 4 safe.fit (by decide)))
  let t1 := op52800409 u
  have pc0 : u.pc = plus p.entry 328 := h.here
  have ev0 : observe u (.moveWide .W32 .MOVZ (.gpr 9) 32 0) = ⟨plus p.entry 328,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb90083e9 t1
  have pc1 : t1.pc = plus p.entry 332 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .W32 (.gpr 9) (.Offset .sp 128)) = ⟨plus p.entry 332,4,Operand.data .bind .windowsArm p (.frame .write 128 4)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,show t1.sp = p.frame .bind .windowsArm from h.sp,plus]
  have loc : t2.pc = plus p.entry 336 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 328 4 .none,cpu .bind .windowsArm p 332 4 (.frame .write 128 4)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨82,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 9) 32 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op52800409_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨83,by decide⟩
      (.str .W32 (.gpr 9) (.Offset .sp 128)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opb90083e9_eq _ t1 align grant]
    exact .nil _
  have frame : MemoryFrame (transient .windows p) u.mem t2.mem := by
    have data : (reg t1 9).setWidth 32 = 32 := by
      rfl
    change MemoryFrame _ _ (u.mem.write32 (u.sp+128) ((reg t1 9).setWidth 32))
    rw [data,h.sp]
    exact intFrame g safe _ 32
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t2,run,⟨⟨broad,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  change intAt (u.mem.write32 (u.sp+128) ((reg t1 9).setWidth 32)) (u.sp+128) = _
  rw [intValue]
  rfl

theorem prime_ioctl_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 140 r d) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 140 4 .none,cpu .bind .windowsArm p 144 4 (.frame .write 136 4)] t ∧
      Positioned .windows p s t 148 r d ∧
      intAt t.mem (optPtr .windowsArm p) = 1 ∧ reg t 0 = reg u 0 := by
  have g := e.geometry
  have safe : Scratch .windows 136 4 := ⟨by decide,by decide⟩
  have address : u.sp+136 = optPtr .windowsArm p := by rw [h.sp];rfl
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  have grant : u.mem.canWrite (u.sp+136) 4 = true := by
    rw [h.sp]
    exact (h.broad.writeable _ _).trans (e.stackWrite _ _ (g.room 136 4 safe.fit (by decide)))
  let t1 := op52800029 u
  have pc0 : u.pc = plus p.entry 140 := h.here
  have ev0 : observe u (.moveWide .W32 .MOVZ (.gpr 9) 1 0) = ⟨plus p.entry 140,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb9008be9 t1
  have pc1 : t1.pc = plus p.entry 144 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .W32 (.gpr 9) (.Offset .sp 136)) = ⟨plus p.entry 144,4,Operand.data .bind .windowsArm p (.frame .write 136 4)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,show t1.sp = p.frame .bind .windowsArm from h.sp,plus]
  have loc : t2.pc = plus p.entry 148 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 140 4 .none,cpu .bind .windowsArm p 144 4 (.frame .write 136 4)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨35,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 9) 1 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op52800029_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨36,by decide⟩
      (.str .W32 (.gpr 9) (.Offset .sp 136)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opb9008be9_eq _ t1 align grant]
    exact .nil _
  have frame : MemoryFrame (transient .windows p) u.mem t2.mem := by
    have data : (reg t1 9).setWidth 32 = 1 := by
      rfl
    change MemoryFrame _ _ (u.mem.write32 (u.sp+136) ((reg t1 9).setWidth 32))
    rw [data,h.sp]
    exact intFrame g safe _ 1
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t2,run,⟨⟨broad,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_,rfl⟩
  rw [← address]
  change intAt (u.mem.write32 (u.sp+136) ((reg t1 9).setWidth 32)) (u.sp+136) = _
  rw [intValue]
  rfl


end Quic.ShellUDP.Bind.ARM64.BindProof
