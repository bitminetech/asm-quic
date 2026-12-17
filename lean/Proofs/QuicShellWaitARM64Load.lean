import Proofs.QuicShellWaitARM64Guard



namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem index (base : Word) (i : Nat) :
    base + BitVec.ofNat 64 i * 40 + 16 = plus base (16+40*i) := by
  simp only [plus,BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [BitVec.mul_comm]
  rw [BitVec.add_assoc,BitVec.add_comm _ 16];rfl

theorem load_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) {us i : Nat}
    (h : Loop .linux p s w us i 140 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 140 4 .none,cpu .wait .linuxArm p 144 4 .none,cpu .wait .linuxArm p 148 4 (.buffer .read (16+40*i) 8)] t ∧
      Loop .linux p s w us i 152 t ∧ reg t 9 = w.sockets[i] := by
  have len := input.permitted.1
  obtain ⟨same,can⟩ := context e h.toStable (16+40*i) (by omega)
  have value : u.mem.read64 (plus p.arg (16+40*i)) = w.sockets[i] :=
    same.trans (Option.some.inj (input.slot i lt))
  let t1 := opd280050a u
  have pc0 : u.pc = plus p.entry 140 := h.loc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 10) 40 0) = ⟨plus p.entry 140,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9b0a4ec9 t1
  have pc1 : t1.pc = plus p.entry 144 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 22) (.gpr 10) (.gpr 19)) = ⟨plus p.entry 144,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf9400929 t2
  have pc2 : t2.pc = plus p.entry 148 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have addr : reg t2 9+16 = plus p.arg (16+40*i) := by
    change reg u 19+reg u 22*40+16 = _
    rw [h.arg,h.idx,index]
  have grant : t2.mem.canRead (reg t2 9+16) 8 = true := by rw [addr];exact can
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 9) 16)) = ⟨plus p.entry 148,4,Operand.data .wait .linuxArm p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes] <;> exact addr
  have loc : t3.pc = plus p.entry 152 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 140 4 .none,cpu .wait .linuxArm p 144 4 .none,cpu .wait .linuxArm p 148 4 (.buffer .read (16+40*i) 8)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨35,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 40 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd280050a_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨36,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 22) (.gpr 10) (.gpr 19)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9b0a4ec9_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨37,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 9) 16)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf9400929_eq _ t2 grant]
    exact .nil _
  refine ⟨t3,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,h.timed,h.count,h.idx,h.rows⟩,?_⟩
  change u.mem.read64 (reg t2 9+16) = _
  rw [addr];exact value

theorem load_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) {us i : Nat}
    (h : Loop .macos p s w us i 104 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 104 4 .none,cpu .wait .macosArm p 108 4 .none,cpu .wait .macosArm p 112 4 (.buffer .read (16+40*i) 8)] t ∧
      Loop .macos p s w us i 116 t ∧ reg t 9 = w.sockets[i] := by
  have len := input.permitted.1
  obtain ⟨same,can⟩ := context e h.toStable (16+40*i) (by omega)
  have value : u.mem.read64 (plus p.arg (16+40*i)) = w.sockets[i] :=
    same.trans (Option.some.inj (input.slot i lt))
  let t1 := opd280050a u
  have pc0 : u.pc = plus p.entry 104 := h.loc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 10) 40 0) = ⟨plus p.entry 104,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9b0a4ec9 t1
  have pc1 : t1.pc = plus p.entry 108 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 22) (.gpr 10) (.gpr 19)) = ⟨plus p.entry 108,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf9400929 t2
  have pc2 : t2.pc = plus p.entry 112 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have addr : reg t2 9+16 = plus p.arg (16+40*i) := by
    change reg u 19+reg u 22*40+16 = _
    rw [h.arg,h.idx,index]
  have grant : t2.mem.canRead (reg t2 9+16) 8 = true := by rw [addr];exact can
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 9) 16)) = ⟨plus p.entry 112,4,Operand.data .wait .macosArm p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes] <;> exact addr
  have loc : t3.pc = plus p.entry 116 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 104 4 .none,cpu .wait .macosArm p 108 4 .none,cpu .wait .macosArm p 112 4 (.buffer .read (16+40*i) 8)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨26,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 40 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd280050a_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨27,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 22) (.gpr 10) (.gpr 19)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9b0a4ec9_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨28,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 9) 16)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf9400929_eq _ t2 grant]
    exact .nil _
  refine ⟨t3,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,h.timed,h.count,h.idx,h.rows⟩,?_⟩
  change u.mem.read64 (reg t2 9+16) = _
  rw [addr];exact value

theorem load_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 100 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 100 4 .none,cpu .wait .windowsArm p 104 4 .none,cpu .wait .windowsArm p 108 4 (.buffer .read (16+40*i) 8)] t ∧
      Loop .windows p s w us i 112 t ∧ reg t 9 = w.sockets[i] := by
  have len := input.permitted.1
  obtain ⟨same,can⟩ := context e h.toStable (16+40*i) (by omega)
  have value : u.mem.read64 (plus p.arg (16+40*i)) = w.sockets[i] :=
    same.trans (Option.some.inj (input.slot i lt))
  let t1 := opd280050a u
  have pc0 : u.pc = plus p.entry 100 := h.loc
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 10) 40 0) = ⟨plus p.entry 100,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op9b0a4ec9 t1
  have pc1 : t1.pc = plus p.entry 104 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 22) (.gpr 10) (.gpr 19)) = ⟨plus p.entry 104,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf9400929 t2
  have pc2 : t2.pc = plus p.entry 108 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have addr : reg t2 9+16 = plus p.arg (16+40*i) := by
    change reg u 19+reg u 22*40+16 = _
    rw [h.arg,h.idx,index]
  have grant : t2.mem.canRead (reg t2 9+16) 8 = true := by rw [addr];exact can
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 9) 16)) = ⟨plus p.entry 108,4,Operand.data .wait .windowsArm p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes] <;> exact addr
  have loc : t3.pc = plus p.entry 112 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 100 4 .none,cpu .wait .windowsArm p 104 4 .none,cpu .wait .windowsArm p 108 4 (.buffer .read (16+40*i) 8)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨25,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 40 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd280050a_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨26,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 22) (.gpr 10) (.gpr 19)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op9b0a4ec9_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨27,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 9) 16)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf9400929_eq _ t2 grant]
    exact .nil _
  refine ⟨t3,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,loc,h.timed,h.count,h.idx,h.rows⟩,?_⟩
  change u.mem.read64 (reg t2 9+16) = _
  rw [addr];exact value

end Quic.ShellTime.ARM64.WaitProof
