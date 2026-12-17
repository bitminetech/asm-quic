import Proofs.QuicShellSendX86Finish
import Proofs.QuicShellSendCursor

namespace Quic.ShellUDP.X86_64.SendProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}

theorem partWord (g : Geometry .send (profile os) p) (f : Frame os p m z)
    {d : Nat} (fit : d+8 ≤ p.extent) :
    z.readSize .q (plus p.list d) = m.readSize .q (plus p.list d) := by
  apply MemoryFrame.read64 f
  intro j hj hit
  have here := offset_in g.part (inside_offset g.part (d := d) (w := 8) fit (by decide)) hj
  exact (g.listApart _ here).1 (.inl hit)

theorem contextWord (g : Geometry .send (profile os) p) (f : Frame os p m z)
    {d : Nat} (fit : d+8 ≤ 176) :
    z.readSize .q (plus p.arg d) = m.readSize .q (plus p.arg d) := by
  apply MemoryFrame.read64 f
  intro j hj hit
  exact g.apart _ (offset_in g.buffer (inside_offset g.buffer (d := d) (w := 8) fit (by decide)) hj) hit

structure LoopState (os : OS) (p : Key) (s : Cpu) (w : Input) (off loc : Nat) (t : Cpu) : Prop
    extends Stable os p s t where
  pc : t.rip = plus p.entry loc
  ctx : t.regs.rbx = p.arg
  here : t.regs.rbp = plus p.list off
  limit : t.regs.r12 = plus p.list (Send.stop w)
  aligned : off % 8 = 0

abbrev Cursor (os : OS) (p : Key) (s : Cpu) (w : Input) (off : Nat) :=
  LoopState os p s w off 31

structure Picked (os : OS) (p : Key) (s : Cpu) (w : Input) (off next loc : Nat) (t : Cpu) : Prop
    extends LoopState os p s w next loc t where
  row : t.regs.r13 = plus p.list off
  startAligned : off % 8 = 0

structure Found (os : OS) (p : Key) (s : Cpu) (w : Input) (off next : Nat) (id _fd : Word) (t : Cpu) : Prop
    extends Picked os p s w off next 60 t where
  index : t.regs.rax = id

theorem start_linux {l : Load .linuxX86} (e : Loaded .send .linux l p s)
    (input : Send.Inputs (platform .linuxX86) ((model .linux).reader s) p w) :
    ∃ t, Segment (engine .linux p) p.ret s (Send.beginPlan p .linuxX86) t ∧ Cursor .linux p s w w.offset t := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_linux e
  have g := e.geometry
  have room := input.minimum
  have read8 : u.mem.readSize .q (p.list+8) = BitVec.ofNat 64 w.offset :=
    (partWord g fr (d := 8) (by omega)).trans (Option.some.inj input.offset)
  have read16 : u.mem.readSize .q (p.list+16) = BitVec.ofNat 64 (occupied w.rows) :=
    (partWord g fr (d := 16) (by omega)).trans (Option.some.inj input.used)
  let t1 := op488b6e08 u
  have pc0 : u.rip = plus p.entry 17 := pos
  have ev0 : observe u ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩ = ⟨plus p.entry 17,4,Operand.data .send .linuxX86 p (.part 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,arg]
  let t2 := op4801f5 t1
  have pc1 : t1.rip = plus p.entry 21 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .add .q (.reg .rbp) (.reg .rsi), 3⟩ = ⟨plus p.entry 21,3,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op4c8b6610 t2
  have pc2 : t2.rip = plus p.entry 24 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩ = ⟨plus p.entry 24,4,Operand.data .send .linuxX86 p (.part 16 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,pos,BitVec.add_assoc,t2,t1,op488b6e08,op4801f5,arg]
  let t4 := op4901ec t3
  have pc3 : t3.rip = plus p.entry 28 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .add .q (.reg .r12) (.reg .rbp), 3⟩ = ⟨plus p.entry 28,3,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have loc : t4.rip = plus p.entry 31 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxX86 p 17 4 (.part 8 8),cpu .send .linuxX86 p 21 3 .none,cpu .send .linuxX86 p 24 4 (.part 16 8),cpu .send .linuxX86 p 28 3 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 17 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b6e08_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 21 3 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rbp) (.reg .rsi), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4801f5_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 24 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4c8b6610_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 28 3 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .r12) (.reg .rbp), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4901ec_eq t3 h.live]
    exact .nil _
  refine ⟨t4,init.append run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,ptr,?_,?_,input.valid.2.2.2.2.1⟩⟩
  · change u.mem.readSize .q (u.regs.rsi+8)+u.regs.rsi = _
    rw [arg,read8,BitVec.add_comm]
    rfl
  · change u.mem.readSize .q (u.regs.rsi+16)+(u.mem.readSize .q (u.regs.rsi+8)+u.regs.rsi) = _
    rw [arg,read8,read16]
    simp [Send.stop,plus,BitVec.ofNat_add,BitVec.add_assoc ] <;> ac_rfl
theorem start_macos {l : Load .macosX86} (e : Loaded .send .macos l p s)
    (input : Send.Inputs (platform .macosX86) ((model .macos).reader s) p w) :
    ∃ t, Segment (engine .macos p) p.ret s (Send.beginPlan p .macosX86) t ∧ Cursor .macos p s w w.offset t := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_macos e
  have g := e.geometry
  have room := input.minimum
  have read8 : u.mem.readSize .q (p.list+8) = BitVec.ofNat 64 w.offset :=
    (partWord g fr (d := 8) (by omega)).trans (Option.some.inj input.offset)
  have read16 : u.mem.readSize .q (p.list+16) = BitVec.ofNat 64 (occupied w.rows) :=
    (partWord g fr (d := 16) (by omega)).trans (Option.some.inj input.used)
  let t1 := op488b6e08 u
  have pc0 : u.rip = plus p.entry 17 := pos
  have ev0 : observe u ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩ = ⟨plus p.entry 17,4,Operand.data .send .macosX86 p (.part 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,arg]
  let t2 := op4801f5 t1
  have pc1 : t1.rip = plus p.entry 21 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .add .q (.reg .rbp) (.reg .rsi), 3⟩ = ⟨plus p.entry 21,3,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op4c8b6610 t2
  have pc2 : t2.rip = plus p.entry 24 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩ = ⟨plus p.entry 24,4,Operand.data .send .macosX86 p (.part 16 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,pos,BitVec.add_assoc,t2,t1,op488b6e08,op4801f5,arg]
  let t4 := op4901ec t3
  have pc3 : t3.rip = plus p.entry 28 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .add .q (.reg .r12) (.reg .rbp), 3⟩ = ⟨plus p.entry 28,3,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have loc : t4.rip = plus p.entry 31 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosX86 p 17 4 (.part 8 8),cpu .send .macosX86 p 21 3 .none,cpu .send .macosX86 p 24 4 (.part 16 8),cpu .send .macosX86 p 28 3 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 17 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b6e08_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 21 3 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rbp) (.reg .rsi), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4801f5_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 24 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4c8b6610_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 28 3 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .r12) (.reg .rbp), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4901ec_eq t3 h.live]
    exact .nil _
  refine ⟨t4,init.append run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,ptr,?_,?_,input.valid.2.2.2.2.1⟩⟩
  · change u.mem.readSize .q (u.regs.rsi+8)+u.regs.rsi = _
    rw [arg,read8,BitVec.add_comm]
    rfl
  · change u.mem.readSize .q (u.regs.rsi+16)+(u.mem.readSize .q (u.regs.rsi+8)+u.regs.rsi) = _
    rw [arg,read8,read16]
    simp [Send.stop,plus,BitVec.ofNat_add,BitVec.add_assoc ] <;> ac_rfl
theorem start_windows {l : Load .windowsX86} (e : Loaded .send .windows l p s)
    (input : Send.Inputs (platform .windowsX86) ((model .windows).reader s) p w) :
    ∃ t, Segment (engine .windows p) p.ret s (Send.beginPlan p .windowsX86) t ∧ Cursor .windows p s w w.offset t := by
  obtain ⟨u,init,h,pos,ptr,arg,fr⟩ := setup_windows e
  have g := e.geometry
  have room := input.minimum
  have read8 : u.mem.readSize .q (p.list+8) = BitVec.ofNat 64 w.offset :=
    (partWord g fr (d := 8) (by omega)).trans (Option.some.inj input.offset)
  have read16 : u.mem.readSize .q (p.list+16) = BitVec.ofNat 64 (occupied w.rows) :=
    (partWord g fr (d := 16) (by omega)).trans (Option.some.inj input.used)
  let t1 := op488b6e08 u
  have pc0 : u.rip = plus p.entry 17 := pos
  have ev0 : observe u ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩ = ⟨plus p.entry 17,4,Operand.data .send .windowsX86 p (.part 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,arg]
  let t2 := op4801f5 t1
  have pc1 : t1.rip = plus p.entry 21 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .add .q (.reg .rbp) (.reg .rsi), 3⟩ = ⟨plus p.entry 21,3,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op4c8b6610 t2
  have pc2 : t2.rip = plus p.entry 24 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩ = ⟨plus p.entry 24,4,Operand.data .send .windowsX86 p (.part 16 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,pos,BitVec.add_assoc,t2,t1,op488b6e08,op4801f5,arg]
  let t4 := op4901ec t3
  have pc3 : t3.rip = plus p.entry 28 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .add .q (.reg .r12) (.reg .rbp), 3⟩ = ⟨plus p.entry 28,3,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have loc : t4.rip = plus p.entry 31 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsX86 p 17 4 (.part 8 8),cpu .send .windowsX86 p 21 3 .none,cpu .send .windowsX86 p 24 4 (.part 16 8),cpu .send .windowsX86 p 28 3 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 17 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b6e08_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 21 3 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rbp) (.reg .rsi), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4801f5_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 24 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r12) (.mem {base := some .rsi, disp := 16}), 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4c8b6610_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 28 3 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .r12) (.reg .rbp), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4901ec_eq t3 h.live]
    exact .nil _
  refine ⟨t4,init.append run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,ptr,?_,?_,input.valid.2.2.2.2.1⟩⟩
  · change u.mem.readSize .q (u.regs.rsi+8)+u.regs.rsi = _
    rw [arg,read8,BitVec.add_comm]
    rfl
  · change u.mem.readSize .q (u.regs.rsi+16)+(u.mem.readSize .q (u.regs.rsi+8)+u.regs.rsi) = _
    rw [arg,read8,read16]
    simp [Send.stop,plus,BitVec.ofNat_add,BitVec.add_assoc ] <;> ac_rfl

end Quic.ShellUDP.X86_64.SendProof
