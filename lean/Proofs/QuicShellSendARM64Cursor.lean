import Proofs.QuicShellSendARM64Finish
import Proofs.QuicShellSendCursor

namespace Quic.ShellUDP.ARM64.SendProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}

theorem partWord (g : Geometry .send (profile os) p) (f : Frame os p m z)
    {d : Nat} (fit : d+8 ≤ p.extent) :
    z.read64 (plus p.list d) = m.read64 (plus p.list d) := by
  apply MemoryFrame.read64 f
  intro j hj hit
  have here := offset_in g.part (inside_offset g.part (d := d) (w := 8) fit (by decide)) hj
  exact (g.listApart _ here).1 (.inl hit)

theorem contextWord (g : Geometry .send (profile os) p) (f : Frame os p m z)
    {d : Nat} (fit : d+8 ≤ 176) :
    z.read64 (plus p.arg d) = m.read64 (plus p.arg d) := by
  apply MemoryFrame.read64 f
  intro j hj hit
  exact g.apart _ (offset_in g.buffer (inside_offset g.buffer (d := d) (w := 8) fit (by decide)) hj) hit

structure LoopState (os : OS) (p : Key) (s : State) (w : Input) (off loc : Nat) (t : State) : Prop
    extends Stable os p s t where
  pc : t.pc = plus p.entry loc
  ctx : reg t 19 = p.arg
  here : reg t 20 = plus p.list off
  limit : reg t 21 = plus p.list (Send.stop w)
  aligned : off % 8 = 0

abbrev Cursor (os : OS) (p : Key) (s : State) (w : Input) (off : Nat) :=
  LoopState os p s w off 48

structure Picked (os : OS) (p : Key) (s : State) (w : Input) (off next loc : Nat) (t : State) : Prop
    extends LoopState os p s w next loc t where
  row : reg t 22 = plus p.list off
  startAligned : off % 8 = 0

structure Found (os : OS) (p : Key) (s : State) (w : Input) (off next : Nat) (id _fd : Word) (t : State) : Prop
    extends Picked os p s w off next 96 t where
  index : reg t 9 = id

theorem start_linux {l : Load .linuxArm} (e : Loaded .send .linux l p s)
    (input : Send.Inputs (platform .linuxArm) ((model .linux).reader s) p w) :
    ∃ t, Segment (engine .linux p) p.ret s (Send.beginPlan p .linuxArm) t ∧ Cursor .linux p s w w.offset t := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_linux e
  have g := e.geometry
  have room := input.minimum
  have read8 : u.mem.read64 (p.list+8) = BitVec.ofNat 64 w.offset :=
    (partWord g fr (d := 8) (by omega)).trans (Option.some.inj input.offset)
  have read16 : u.mem.read64 (p.list+16) = BitVec.ofNat 64 (occupied w.rows) :=
    (partWord g fr (d := 16) (by omega)).trans (Option.some.inj input.used)
  have can8 : u.mem.canRead (reg u 1+8) 8 = true := by
    rw [arg]
    exact fr.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 8) (w := 8) (by change 8+8 ≤ p.extent;omega) (by decide)))
  have can16 : u.mem.canRead (reg u 1+16) 8 = true := by
    rw [arg]
    exact fr.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 16) (w := 8) (by change 16+8 ≤ p.extent;omega) (by decide)))
  have src := arg
  simp [reg,RegFile.read] at src
  let t1 := opf9400429 u
  have pc0 : u.pc = plus p.entry 32 := pos
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)) = ⟨plus p.entry 32,4,Operand.data .send .linuxArm p (.part 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,RegFile.read,src]
  let t2 := op8b090034 t1
  have pc1 : t1.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .ADD (.gpr 20) (.gpr 1) (.gpr 9) .LSL 0) = ⟨plus p.entry 36,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf940082a t2
  have pc2 : t2.pc = plus p.entry 40 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 1) 16)) = ⟨plus p.entry 40,4,Operand.data .send .linuxArm p (.part 16 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus,pos,BitVec.add_assoc,t2,t1,opf9400429,op8b090034,RegFile.write,RegFile.read,src]
  let t4 := op8b0a0295 t3
  have pc3 : t3.pc = plus p.entry 44 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubShift .W64 .ADD (.gpr 21) (.gpr 20) (.gpr 10) .LSL 0) = ⟨plus p.entry 44,4,Operand.data .send .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have loc : t4.pc = plus p.entry 48 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxArm p 32 4 (.part 8 8),cpu .send .linuxArm p 36 4 .none,cpu .send .linuxArm p 40 4 (.part 16 8),cpu .send .linuxArm p 44 4 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400429_eq _ u can8]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨9,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 20) (.gpr 1) (.gpr 9) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op8b090034_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨10,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 1) 16)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf940082a_eq _ t2 can16]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨11,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 21) (.gpr 20) (.gpr 10) .LSL 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op8b0a0295_eq _ t3]
    exact .nil _
  refine ⟨t4,init.append run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,ptr,?_,?_,input.valid.2.2.2.2.1⟩⟩
  · change reg u 1 + u.mem.read64 (reg u 1+8) = _
    rw [arg,read8]
    rfl
  · change reg u 1 + u.mem.read64 (reg u 1+8) + u.mem.read64 (reg u 1+16) = _
    rw [arg,read8,read16]
    simp [Send.stop,plus,BitVec.ofNat_add,BitVec.add_assoc ] <;> ac_rfl
theorem start_macos {l : Load .macosArm} (e : Loaded .send .macos l p s)
    (input : Send.Inputs (platform .macosArm) ((model .macos).reader s) p w) :
    ∃ t, Segment (engine .macos p) p.ret s (Send.beginPlan p .macosArm) t ∧ Cursor .macos p s w w.offset t := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_macos e
  have g := e.geometry
  have room := input.minimum
  have read8 : u.mem.read64 (p.list+8) = BitVec.ofNat 64 w.offset :=
    (partWord g fr (d := 8) (by omega)).trans (Option.some.inj input.offset)
  have read16 : u.mem.read64 (p.list+16) = BitVec.ofNat 64 (occupied w.rows) :=
    (partWord g fr (d := 16) (by omega)).trans (Option.some.inj input.used)
  have can8 : u.mem.canRead (reg u 1+8) 8 = true := by
    rw [arg]
    exact fr.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 8) (w := 8) (by change 8+8 ≤ p.extent;omega) (by decide)))
  have can16 : u.mem.canRead (reg u 1+16) 8 = true := by
    rw [arg]
    exact fr.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 16) (w := 8) (by change 16+8 ≤ p.extent;omega) (by decide)))
  have src := arg
  simp [reg,RegFile.read] at src
  let t1 := opf9400429 u
  have pc0 : u.pc = plus p.entry 32 := pos
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)) = ⟨plus p.entry 32,4,Operand.data .send .macosArm p (.part 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,RegFile.read,src]
  let t2 := op8b090034 t1
  have pc1 : t1.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .ADD (.gpr 20) (.gpr 1) (.gpr 9) .LSL 0) = ⟨plus p.entry 36,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf940082a t2
  have pc2 : t2.pc = plus p.entry 40 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 1) 16)) = ⟨plus p.entry 40,4,Operand.data .send .macosArm p (.part 16 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus,pos,BitVec.add_assoc,t2,t1,opf9400429,op8b090034,RegFile.write,RegFile.read,src]
  let t4 := op8b0a0295 t3
  have pc3 : t3.pc = plus p.entry 44 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubShift .W64 .ADD (.gpr 21) (.gpr 20) (.gpr 10) .LSL 0) = ⟨plus p.entry 44,4,Operand.data .send .macosArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have loc : t4.pc = plus p.entry 48 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosArm p 32 4 (.part 8 8),cpu .send .macosArm p 36 4 .none,cpu .send .macosArm p 40 4 (.part 16 8),cpu .send .macosArm p 44 4 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400429_eq _ u can8]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨9,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 20) (.gpr 1) (.gpr 9) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op8b090034_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨10,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 1) 16)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf940082a_eq _ t2 can16]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨11,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 21) (.gpr 20) (.gpr 10) .LSL 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op8b0a0295_eq _ t3]
    exact .nil _
  refine ⟨t4,init.append run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,ptr,?_,?_,input.valid.2.2.2.2.1⟩⟩
  · change reg u 1 + u.mem.read64 (reg u 1+8) = _
    rw [arg,read8]
    rfl
  · change reg u 1 + u.mem.read64 (reg u 1+8) + u.mem.read64 (reg u 1+16) = _
    rw [arg,read8,read16]
    simp [Send.stop,plus,BitVec.ofNat_add,BitVec.add_assoc ] <;> ac_rfl
theorem start_windows {l : Load .windowsArm} (e : Loaded .send .windows l p s)
    (input : Send.Inputs (platform .windowsArm) ((model .windows).reader s) p w) :
    ∃ t, Segment (engine .windows p) p.ret s (Send.beginPlan p .windowsArm) t ∧ Cursor .windows p s w w.offset t := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_windows e
  have g := e.geometry
  have room := input.minimum
  have read8 : u.mem.read64 (p.list+8) = BitVec.ofNat 64 w.offset :=
    (partWord g fr (d := 8) (by omega)).trans (Option.some.inj input.offset)
  have read16 : u.mem.read64 (p.list+16) = BitVec.ofNat 64 (occupied w.rows) :=
    (partWord g fr (d := 16) (by omega)).trans (Option.some.inj input.used)
  have can8 : u.mem.canRead (reg u 1+8) 8 = true := by
    rw [arg]
    exact fr.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 8) (w := 8) (by change 8+8 ≤ p.extent;omega) (by decide)))
  have can16 : u.mem.canRead (reg u 1+16) 8 = true := by
    rw [arg]
    exact fr.readable _ _ (e.listRead _ _ (inside_offset g.part (d := 16) (w := 8) (by change 16+8 ≤ p.extent;omega) (by decide)))
  have src := arg
  simp [reg,RegFile.read] at src
  let t1 := opf9400429 u
  have pc0 : u.pc = plus p.entry 32 := pos
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)) = ⟨plus p.entry 32,4,Operand.data .send .windowsArm p (.part 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,plus,RegFile.read,src]
  let t2 := op8b090034 t1
  have pc1 : t1.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubShift .W64 .ADD (.gpr 20) (.gpr 1) (.gpr 9) .LSL 0) = ⟨plus p.entry 36,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opf940082a t2
  have pc2 : t2.pc = plus p.entry 40 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 1) 16)) = ⟨plus p.entry 40,4,Operand.data .send .windowsArm p (.part 16 8)⟩ := by
    simp [observe,pc2,Operand.data,State.readReg64,MemWidth.bytes,plus,pos,BitVec.add_assoc,t2,t1,opf9400429,op8b090034,RegFile.write,RegFile.read,src]
  let t4 := op8b0a0295 t3
  have pc3 : t3.pc = plus p.entry 44 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubShift .W64 .ADD (.gpr 21) (.gpr 20) (.gpr 10) .LSL 0) = ⟨plus p.entry 44,4,Operand.data .send .windowsArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have loc : t4.pc = plus p.entry 48 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsArm p 32 4 (.part 8 8),cpu .send .windowsArm p 36 4 .none,cpu .send .windowsArm p 40 4 (.part 16 8),cpu .send .windowsArm p 44 4 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400429_eq _ u can8]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨9,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 20) (.gpr 1) (.gpr 9) .LSL 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op8b090034_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨10,by decide⟩
      (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 1) 16)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opf940082a_eq _ t2 can16]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨11,by decide⟩
      (.addSubShift .W64 .ADD (.gpr 21) (.gpr 20) (.gpr 10) .LSL 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op8b0a0295_eq _ t3]
    exact .nil _
  refine ⟨t4,init.append run,⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,ptr,?_,?_,input.valid.2.2.2.2.1⟩⟩
  · change reg u 1 + u.mem.read64 (reg u 1+8) = _
    rw [arg,read8]
    rfl
  · change reg u 1 + u.mem.read64 (reg u 1+8) + u.mem.read64 (reg u 1+16) = _
    rw [arg,read8,read16]
    simp [Send.stop,plus,BitVec.ofNat_add,BitVec.add_assoc ] <;> ac_rfl

end Quic.ShellUDP.ARM64.SendProof
