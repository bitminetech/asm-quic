import Proofs.QuicShellBindARM64EncodeEntry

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
variable {r : Report}

theorem call_encode_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s) (w : Input)
    (h : Positioned .linux p s u 248 r (some fd)) :
    ∃ t, Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 248 4 .none,cpu .bind .linuxArm p 252 4 .none,cpu .bind .linuxArm p 256 4 .none,cpu .bind .linuxArm p 260 4 .none] t ∧
      EncodedEntry .linux p s w r fd t := by
  have g := e.geometry
  let t1 := opaa1403e0 u
  have pc0 : u.pc = plus p.entry 248 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) = ⟨plus p.entry 248,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op910183e1 t1
  have pc1 : t1.pc = plus p.entry 252 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 252,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910203e2 t2
  have pc2 : t2.pc = plus p.entry 256 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) = ⟨plus p.entry 256,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 260 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 248 4 .none,cpu .bind .linuxArm p 252 4 .none,cpu .bind .linuxArm p 256 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨62,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1403e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨63,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨64,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910203e2_eq _ t2]
    exact .nil _
  have atChild : t3.pc+(-548) = ShellSockaddr.Registered.linkedEntry .linuxArm+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x251e50#64+l.slide)+260+(-548) = 0x251d30#64+l.slide
    bv_omega
  have cont : t3.pc+4 = plus p.entry 264 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff77 t3
  have atCall : t3.pc = plus p.entry 260 := loc
  have callEvent : observe t3 (.bl (-548)) = ⟨plus p.entry 260,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,atCall,Operand.data]
  have edge : Segment (engine .linux p env) p.ret t3 [cpu .bind .linuxArm p 260 4 .none] v := by
    refine congrStep (bodyStep (t := t3) e h.broad ⟨65,by decide⟩
      (.bl (-548)) (by rfl) atCall h.live (by intro h;cases h) ?_) callEvent
    rw [op97ffff77_eq _ t3]
    exact .nil _
  refine ⟨v,run.append edge,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,
    h.broad,h.stored,h.live,h.sp,atChild,cont,?_,h.x18,h.vec,h.tp⟩
  change (⟨reg u 20,plus u.sp 96,
    plus u.sp 128⟩ : ShellSockaddr.Buffers) = _
  rw [h.input,h.sp]
  rfl

theorem call_encode_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s) (w : Input)
    (h : Positioned .macos p s u 312 r (some fd)) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 312 4 .none,cpu .bind .macosArm p 316 4 .none,cpu .bind .macosArm p 320 4 .none,cpu .bind .macosArm p 324 4 .none] t ∧
      EncodedEntry .macos p s w r fd t := by
  have g := e.geometry
  let t1 := opaa1403e0 u
  have pc0 : u.pc = plus p.entry 312 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) = ⟨plus p.entry 312,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op910183e1 t1
  have pc1 : t1.pc = plus p.entry 316 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 316,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910203e2 t2
  have pc2 : t2.pc = plus p.entry 320 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) = ⟨plus p.entry 320,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 324 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 312 4 .none,cpu .bind .macosArm p 316 4 .none,cpu .bind .macosArm p 320 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨78,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1403e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨79,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨80,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910203e2_eq _ t2]
    exact .nil _
  have atChild : t3.pc+(-628) = ShellSockaddr.Registered.linkedEntry .macosArm+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x1000140f0#64+l.slide)+324+(-628) = 0x100013fc0#64+l.slide
    bv_omega
  have cont : t3.pc+4 = plus p.entry 328 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff63 t3
  have atCall : t3.pc = plus p.entry 324 := loc
  have callEvent : observe t3 (.bl (-628)) = ⟨plus p.entry 324,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,atCall,Operand.data]
  have edge : Segment (engine .macos p env) p.ret t3 [cpu .bind .macosArm p 324 4 .none] v := by
    refine congrStep (bodyStep (t := t3) e h.broad ⟨81,by decide⟩
      (.bl (-628)) (by rfl) atCall h.live (by intro h;cases h) ?_) callEvent
    rw [op97ffff63_eq _ t3]
    exact .nil _
  refine ⟨v,run.append edge,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,
    h.broad,h.stored,h.live,h.sp,atChild,cont,?_,h.x18,h.vec,h.tp⟩
  change (⟨reg u 20,plus u.sp 96,
    plus u.sp 128⟩ : ShellSockaddr.Buffers) = _
  rw [h.input,h.sp]
  rfl

theorem call_encode_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s) (w : Input)
    (h : Positioned .windows p s u 292 r (some fd)) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 292 4 .none,cpu .bind .windowsArm p 296 4 .none,cpu .bind .windowsArm p 300 4 .none,cpu .bind .windowsArm p 304 4 .none] t ∧
      EncodedEntry .windows p s w r fd t := by
  have g := e.geometry
  let t1 := opaa1403e0 u
  have pc0 : u.pc = plus p.entry 292 := h.here
  have ev0 : observe u (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) = ⟨plus p.entry 292,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op910183e1 t1
  have pc1 : t1.pc = plus p.entry 296 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) = ⟨plus p.entry 296,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op910203e2 t2
  have pc2 : t2.pc = plus p.entry 300 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) = ⟨plus p.entry 300,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.pc = plus p.entry 304 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 292 4 .none,cpu .bind .windowsArm p 296 4 .none,cpu .bind .windowsArm p 300 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨73,by decide⟩
      (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opaa1403e0_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨74,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op910183e1_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨75,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op910203e2_eq _ t2]
    exact .nil _
  have atChild : t3.pc+(-704) = ShellSockaddr.Registered.linkedEntry .windowsArm+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001cde0#64+l.slide)+304+(-704) = 0x14001cc50#64+l.slide
    bv_omega
  have cont : t3.pc+4 = plus p.entry 308 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := op97ffff50 t3
  have atCall : t3.pc = plus p.entry 304 := loc
  have callEvent : observe t3 (.bl (-704)) = ⟨plus p.entry 304,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,atCall,Operand.data]
  have edge : Segment (engine .windows p env) p.ret t3 [cpu .bind .windowsArm p 304 4 .none] v := by
    refine congrStep (bodyStep (t := t3) e h.broad ⟨76,by decide⟩
      (.bl (-704)) (by rfl) atCall h.live (by intro h;cases h) ?_) callEvent
    rw [op97ffff50_eq _ t3]
    exact .nil _
  refine ⟨v,run.append edge,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,
    h.broad,h.stored,h.live,h.sp,atChild,cont,?_,h.x18,h.vec,h.tp⟩
  change (⟨reg u 20,plus u.sp 96,
    plus u.sp 128⟩ : ShellSockaddr.Buffers) = _
  rw [h.input,h.sp]
  rfl

end Quic.ShellUDP.Bind.ARM64.BindProof
