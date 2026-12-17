import Proofs.QuicShellBindARM64HelperEntry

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

open Quic.ShellBind (Report Outcome)
variable {r : Report} {d : Option Word} {o : Outcome} {target back : Word}

theorem prep_mode {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 120 r (some fd)) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 120 4 (.frame .write 96 8),cpu .bind .macosArm p 124 4 .none,cpu .bind .macosArm p 128 4 (.frame .write 104 8),cpu .bind .macosArm p 132 4 .none,cpu .bind .macosArm p 136 4 (.frame .write 112 8),cpu .bind .macosArm p 140 4 .none,cpu .bind .macosArm p 144 4 .none] t ∧
      Positioned .macos p s t 148 r (some fd) ∧
      (reg t 0 = addr .macosArm p ∧ reg t 1 = addr .macosArm p+24) ∧
      t.mem.read64 (addr .macosArm p) = fd ∧ t.mem.read64 (addr .macosArm p+8) = 4 ∧ t.mem.read64 (addr .macosArm p+16) = 4 := by
  have g := e.geometry
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  let t1 := opf90033f6 u
  have pc0 : u.pc = plus p.entry 120 := h.here
  have ev0 : observe u (.str .X64 (.gpr 22) (.Offset .sp 96)) = ⟨plus p.entry 120,4,Operand.data .bind .macosArm p (.frame .write 96 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.sp = p.frame .bind .macosArm from h.sp,plus]
  let t2 := opd2800089 t1
  have pc1 : t1.pc = plus p.entry 124 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 9) 4 0) = ⟨plus p.entry 124,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf90037e9 t2
  have pc2 : t2.pc = plus p.entry 128 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.str .X64 (.gpr 9) (.Offset .sp 104)) = ⟨plus p.entry 128,4,Operand.data .bind .macosArm p (.frame .write 104 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,show t2.sp = p.frame .bind .macosArm from h.sp,plus]
  let t4 := opd2800089 t3
  have pc3 : t3.pc = plus p.entry 132 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.moveWide .W64 .MOVZ (.gpr 9) 4 0) = ⟨plus p.entry 132,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opf9003be9 t4
  have pc4 : t4.pc = plus p.entry 136 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.str .X64 (.gpr 9) (.Offset .sp 112)) = ⟨plus p.entry 136,4,Operand.data .bind .macosArm p (.frame .write 112 8)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,show t4.sp = p.frame .bind .macosArm from h.sp,plus]
  let t6 := op910183e0 t5
  have pc5 : t5.pc = plus p.entry 140 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 140,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := op9101e3e1 t6
  have pc6 : t6.pc = plus p.entry 144 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 (.addSubImm .W64 .ADD (.gpr 1) .sp 120 false) = ⟨plus p.entry 144,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  have wr0 : t1.mem = u.mem.write64 (u.sp+96) (reg u 22) := rfl
  have mem0 : MemoryFrame (transient .macos p) u.mem t1.mem := by
    rw [wr0,h.sp]
    exact MemoryFrame.word _ _ _ (fun a ha => scratchSafe g (off := 96) (n := 8)
      ⟨by decide,by decide⟩ _ ⟨a,ha,rfl⟩)
  have grant0 : u.mem.canWrite (u.sp+96) 8 = true := by
    rw [h.sp]
    exact (h.broad.writeable _ _).trans (e.stackWrite _ _ (g.room 96 8 (by decide) (by decide)))
  obtain ⟨wide0,stored0,draft0⟩ := h.stack g (mem0)
  have wr1 : t3.mem = t1.mem.write64 (u.sp+104) (4) := rfl
  have mem1 : MemoryFrame (transient .macos p) t1.mem t3.mem := by
    rw [wr1,h.sp]
    exact MemoryFrame.word _ _ _ (fun a ha => scratchSafe g (off := 104) (n := 8)
      ⟨by decide,by decide⟩ _ ⟨a,ha,rfl⟩)
  have grant1 : t2.mem.canWrite (u.sp+104) 8 = true := by
    rw [h.sp]
    exact (wide0.writeable _ _).trans (e.stackWrite _ _ (g.room 104 8 (by decide) (by decide)))
  obtain ⟨wide1,stored1,draft1⟩ := h.stack g (MemoryFrame.trans (mem0) mem1)
  have wr2 : t5.mem = t3.mem.write64 (u.sp+112) (4) := rfl
  have mem2 : MemoryFrame (transient .macos p) t3.mem t5.mem := by
    rw [wr2,h.sp]
    exact MemoryFrame.word _ _ _ (fun a ha => scratchSafe g (off := 112) (n := 8)
      ⟨by decide,by decide⟩ _ ⟨a,ha,rfl⟩)
  have grant2 : t4.mem.canWrite (u.sp+112) 8 = true := by
    rw [h.sp]
    exact (wide1.writeable _ _).trans (e.stackWrite _ _ (g.room 112 8 (by decide) (by decide)))
  obtain ⟨wide2,stored2,draft2⟩ := h.stack g (MemoryFrame.trans (MemoryFrame.trans (mem0) mem1) mem2)
  have here : t7.pc = plus p.entry 148 := by
    change t6.pc+4 = _
    rw [pc6];simp [plus,BitVec.add_assoc]
  refine ⟨t7,?_,⟨⟨wide2,stored2,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft2⟩,here⟩,?_,?_ ,?_ ,?_ ⟩
  · refine congrStep (bodyStep (t := u) e h.broad ⟨30,by decide⟩
      (.str .X64 (.gpr 22) (.Offset .sp 96)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf90033f6_eq _ u align grant0]
    refine congrStep (bodyStep (t := t1) e wide0 ⟨31,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 9) 4 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2800089_eq _ t1]
    refine congrStep (bodyStep (t := t2) e wide0 ⟨32,by decide⟩
      (.str .X64 (.gpr 9) (.Offset .sp 104)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf90037e9_eq _ t2 align grant1]
    refine congrStep (bodyStep (t := t3) e wide1 ⟨33,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 9) 4 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opd2800089_eq _ t3]
    refine congrStep (bodyStep (t := t4) e wide1 ⟨34,by decide⟩
      (.str .X64 (.gpr 9) (.Offset .sp 112)) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opf9003be9_eq _ t4 align grant2]
    refine congrStep (bodyStep (t := t5) e wide2 ⟨35,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op910183e0_eq _ t5]
    refine congrStep (bodyStep (t := t6) e wide2 ⟨36,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 120 false) (by rfl) pc6 h.live (by intro h;cases h) ?_) ev6
    rw [op9101e3e1_eq _ t6]
    exact .nil _
  · change u.sp+96 = addr .macosArm p ∧ u.sp+120 = addr .macosArm p+24
    rw [h.sp]
    simp [addr,addrOffset,plus,BitVec.add_assoc] <;> rfl
  · change t5.mem.read64 (addr .macosArm p) = _
    rw [wr2,h.sp,Quic.StreamCredit.ARM64.read64_write64_other]
    case apart =>
      intro i hi j hj
      change p.frame .bind .macosArm+96+BitVec.ofNat 64 i ≠
        p.frame .bind .macosArm+112+BitVec.ofNat 64 j
      bv_omega
    rw [wr1,h.sp,Quic.StreamCredit.ARM64.read64_write64_other]
    case apart =>
      intro i hi j hj
      change p.frame .bind .macosArm+96+BitVec.ofNat 64 i ≠
        p.frame .bind .macosArm+104+BitVec.ofNat 64 j
      bv_omega
    rw [wr0,h.sp]
    simp only [addr,addrOffset,plus,BitVec.add_assoc]
    exact (Quic.StreamCredit.ARM64.read64_write64 _ _ _).trans (h.handle fd rfl)
  · change t5.mem.read64 (addr .macosArm p+8) = _
    rw [wr2,h.sp,Quic.StreamCredit.ARM64.read64_write64_other]
    case apart =>
      intro i hi j hj
      change p.frame .bind .macosArm+96+8+BitVec.ofNat 64 i ≠
        p.frame .bind .macosArm+112+BitVec.ofNat 64 j
      bv_omega
    rw [wr1,h.sp]
    simp only [addr,addrOffset,plus,BitVec.add_assoc]
    exact Quic.StreamCredit.ARM64.read64_write64 _ _ _
  · change t5.mem.read64 (addr .macosArm p+16) = _
    rw [wr2,h.sp]
    simp only [addr,addrOffset,plus,BitVec.add_assoc]
    exact Quic.StreamCredit.ARM64.read64_write64 _ _ _

theorem prep_flag {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 164 r (some fd))
    (saved : u.mem.read64 (addr .macosArm p) = fd) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 164 4 .none,cpu .bind .macosArm p 168 4 (.frame .write 104 8),cpu .bind .macosArm p 172 4 .none,cpu .bind .macosArm p 176 4 (.frame .write 112 8),cpu .bind .macosArm p 180 4 .none,cpu .bind .macosArm p 184 4 .none] t ∧
      Positioned .macos p s t 188 r (some fd) ∧
      (reg t 0 = addr .macosArm p ∧ reg t 1 = addr .macosArm p+24) ∧
      t.mem.read64 (addr .macosArm p) = fd ∧ t.mem.read64 (addr .macosArm p+8) = 2 ∧ t.mem.read64 (addr .macosArm p+16) = 1 := by
  have g := e.geometry
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  let t1 := opd2800049 u
  have pc0 : u.pc = plus p.entry 164 := h.here
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 9) 2 0) = ⟨plus p.entry 164,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opf90037e9 t1
  have pc1 : t1.pc = plus p.entry 168 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .X64 (.gpr 9) (.Offset .sp 104)) = ⟨plus p.entry 168,4,Operand.data .bind .macosArm p (.frame .write 104 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,show t1.sp = p.frame .bind .macosArm from h.sp,plus]
  let t3 := opd2800029 t2
  have pc2 : t2.pc = plus p.entry 172 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.moveWide .W64 .MOVZ (.gpr 9) 1 0) = ⟨plus p.entry 172,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opf9003be9 t3
  have pc3 : t3.pc = plus p.entry 176 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.str .X64 (.gpr 9) (.Offset .sp 112)) = ⟨plus p.entry 176,4,Operand.data .bind .macosArm p (.frame .write 112 8)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,show t3.sp = p.frame .bind .macosArm from h.sp,plus]
  let t5 := op910183e0 t4
  have pc4 : t4.pc = plus p.entry 180 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 180,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op9101e3e1 t5
  have pc5 : t5.pc = plus p.entry 184 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 (.addSubImm .W64 .ADD (.gpr 1) .sp 120 false) = ⟨plus p.entry 184,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have wr1 : t2.mem = u.mem.write64 (u.sp+104) (2) := rfl
  have mem1 : MemoryFrame (transient .macos p) u.mem t2.mem := by
    rw [wr1,h.sp]
    exact MemoryFrame.word _ _ _ (fun a ha => scratchSafe g (off := 104) (n := 8)
      ⟨by decide,by decide⟩ _ ⟨a,ha,rfl⟩)
  have grant1 : t1.mem.canWrite (u.sp+104) 8 = true := by
    rw [h.sp]
    exact (h.broad.writeable _ _).trans (e.stackWrite _ _ (g.room 104 8 (by decide) (by decide)))
  obtain ⟨wide1,stored1,draft1⟩ := h.stack g (mem1)
  have wr2 : t4.mem = t2.mem.write64 (u.sp+112) (1) := rfl
  have mem2 : MemoryFrame (transient .macos p) t2.mem t4.mem := by
    rw [wr2,h.sp]
    exact MemoryFrame.word _ _ _ (fun a ha => scratchSafe g (off := 112) (n := 8)
      ⟨by decide,by decide⟩ _ ⟨a,ha,rfl⟩)
  have grant2 : t3.mem.canWrite (u.sp+112) 8 = true := by
    rw [h.sp]
    exact (wide1.writeable _ _).trans (e.stackWrite _ _ (g.room 112 8 (by decide) (by decide)))
  obtain ⟨wide2,stored2,draft2⟩ := h.stack g (MemoryFrame.trans (mem1) mem2)
  have here : t6.pc = plus p.entry 188 := by
    change t5.pc+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  refine ⟨t6,?_,⟨⟨wide2,stored2,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft2⟩,here⟩,?_,?_ ,?_ ,?_ ⟩
  · refine congrStep (bodyStep (t := u) e h.broad ⟨41,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 9) 2 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800049_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨42,by decide⟩
      (.str .X64 (.gpr 9) (.Offset .sp 104)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf90037e9_eq _ t1 align grant1]
    refine congrStep (bodyStep (t := t2) e wide1 ⟨43,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 9) 1 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opd2800029_eq _ t2]
    refine congrStep (bodyStep (t := t3) e wide1 ⟨44,by decide⟩
      (.str .X64 (.gpr 9) (.Offset .sp 112)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opf9003be9_eq _ t3 align grant2]
    refine congrStep (bodyStep (t := t4) e wide2 ⟨45,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [op910183e0_eq _ t4]
    refine congrStep (bodyStep (t := t5) e wide2 ⟨46,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 120 false) (by rfl) pc5 h.live (by intro h;cases h) ?_) ev5
    rw [op9101e3e1_eq _ t5]
    exact .nil _
  · change u.sp+96 = addr .macosArm p ∧ u.sp+120 = addr .macosArm p+24
    rw [h.sp]
    simp [addr,addrOffset,plus,BitVec.add_assoc] <;> rfl
  · change t4.mem.read64 (addr .macosArm p) = _
    rw [wr2,h.sp,Quic.StreamCredit.ARM64.read64_write64_other]
    case apart =>
      intro i hi j hj
      change p.frame .bind .macosArm+96+BitVec.ofNat 64 i ≠
        p.frame .bind .macosArm+112+BitVec.ofNat 64 j
      bv_omega
    rw [wr1,h.sp,Quic.StreamCredit.ARM64.read64_write64_other]
    case apart =>
      intro i hi j hj
      change p.frame .bind .macosArm+96+BitVec.ofNat 64 i ≠
        p.frame .bind .macosArm+104+BitVec.ofNat 64 j
      bv_omega
    exact saved
  · change t4.mem.read64 (addr .macosArm p+8) = _
    rw [wr2,h.sp,Quic.StreamCredit.ARM64.read64_write64_other]
    case apart =>
      intro i hi j hj
      change p.frame .bind .macosArm+96+8+BitVec.ofNat 64 i ≠
        p.frame .bind .macosArm+112+BitVec.ofNat 64 j
      bv_omega
    rw [wr1,h.sp]
    simp only [addr,addrOffset,plus,BitVec.add_assoc]
    exact Quic.StreamCredit.ARM64.read64_write64 _ _ _
  · change t4.mem.read64 (addr .macosArm p+16) = _
    rw [wr2,h.sp]
    simp only [addr,addrOffset,plus,BitVec.add_assoc]
    exact Quic.StreamCredit.ARM64.read64_write64 _ _ _

theorem prep_reset {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 168 r (some fd)) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 168 4 (.frame .write 96 8),cpu .bind .windowsArm p 172 4 .none,cpu .bind .windowsArm p 176 4 .none] t ∧
      Positioned .windows p s t 180 r (some fd) ∧
      (reg t 0 = addr .windowsArm p ∧ reg t 1 = addr .windowsArm p+8) ∧
      t.mem.read64 (addr .windowsArm p) = fd := by
  have g := e.geometry
  have align : u.spAligned = true :=
    Quic.StreamAdvance.ARM64.spAligned_of_mod _ (by rw [h.sp];exact alignedFrame g)
  let t1 := opf90033f6 u
  have pc0 : u.pc = plus p.entry 168 := h.here
  have ev0 : observe u (.str .X64 (.gpr 22) (.Offset .sp 96)) = ⟨plus p.entry 168,4,Operand.data .bind .windowsArm p (.frame .write 96 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.sp = p.frame .bind .windowsArm from h.sp,plus]
  let t2 := op910183e0 t1
  have pc1 : t1.pc = plus p.entry 172 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 172,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op91002001 t2
  have pc2 : t2.pc = plus p.entry 176 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 1) (.gpr 0) 8 false) = ⟨plus p.entry 176,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have wr0 : t1.mem = u.mem.write64 (u.sp+96) (reg u 22) := rfl
  have mem0 : MemoryFrame (transient .windows p) u.mem t1.mem := by
    rw [wr0,h.sp]
    exact MemoryFrame.word _ _ _ (fun a ha => scratchSafe g (off := 96) (n := 8)
      ⟨by decide,by decide⟩ _ ⟨a,ha,rfl⟩)
  have grant0 : u.mem.canWrite (u.sp+96) 8 = true := by
    rw [h.sp]
    exact (h.broad.writeable _ _).trans (e.stackWrite _ _ (g.room 96 8 (by decide) (by decide)))
  obtain ⟨wide0,stored0,draft0⟩ := h.stack g (mem0)
  have here : t3.pc = plus p.entry 180 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  refine ⟨t3,?_,⟨⟨wide0,stored0,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft0⟩,here⟩,?_,?_ ⟩
  · refine congrStep (bodyStep (t := u) e h.broad ⟨42,by decide⟩
      (.str .X64 (.gpr 22) (.Offset .sp 96)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf90033f6_eq _ u align grant0]
    refine congrStep (bodyStep (t := t1) e wide0 ⟨43,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e0_eq _ t1]
    refine congrStep (bodyStep (t := t2) e wide0 ⟨44,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 0) 8 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op91002001_eq _ t2]
    exact .nil _
  · change u.sp+96 = addr .windowsArm p ∧ u.sp+96+8 = addr .windowsArm p+8
    rw [h.sp]
    simp [addr,addrOffset,plus,BitVec.add_assoc] <;> rfl
  · change t1.mem.read64 (addr .windowsArm p) = _
    rw [wr0,h.sp]
    simp only [addr,addrOffset,plus,BitVec.add_assoc]
    exact (Quic.StreamCredit.ARM64.read64_write64 _ _ _).trans (h.handle fd rfl)

end Quic.ShellUDP.Bind.ARM64.BindProof
