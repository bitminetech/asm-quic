import Proofs.QuicShellBindARM64TableOps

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
variable {rpt : Report}

structure RowReady (os : OS) (p : Key) (s t : State) (w : Input)
    (env : Replies) (fd : Word) (loc : Nat) : Prop extends Stable os p s t where
  here : t.pc = plus p.entry loc
  ctx : reg t 19 = p.arg
  output : reg t 21 = p.list
  slot : reg t 23 = plus p.arg (rowBase w)
  data : Named os p w env t.mem
  row : Row p ((model os).reader s) ((model os).reader t) w fd

structure IndexReady (os : OS) (p : Key) (s t : State) (w : Input)
    (env : Replies) (fd : Word) (loc : Nat) : Prop extends Stable os p s t where
  here : t.pc = plus p.entry loc
  output : reg t 21 = p.list
  data : Named os p w env t.mem
  row : Committed p ((model os).reader s) ((model os).reader t) w env fd

theorem stage_publish_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (input : Inputs .linux ((model .linux).reader s) p w) (room : w.sockets.length < 4)
    (h : Positioned .linux p s u 328 rpt (some fd))
    (data : Named .linux p w env u.mem) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxArm p 328 4 (.buffer .read 8 8),cpu .bind .linuxArm p 332 4 .none,cpu .bind .linuxArm p 336 4 .none,cpu .bind .linuxArm p 340 4 .none,cpu .bind .linuxArm p 344 4 (.buffer .write (16+40*w.sockets.length) 8)] t ∧
      RowReady .linux p s t w env fd 348 := by
  have g := e.geometry
  have count := tableCount (os := .linux) (s := s) (t := u) g h.broad input h.draft.context
  have bounds := rowBounds room
  have num : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx];exact Option.some.inj count
  have grant : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [h.ctx]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8)
      (show 8+8 ≤ 176 by decide) (by decide)))
  let t1 := opf9400669 u
  have pc0 : u.pc = plus p.entry 328 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 328,4,Operand.data .bind .linuxArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 19#5 = p.arg from h.ctx,plus]
  let t2 := opd280050a t1
  have pc1 : t1.pc = plus p.entry 332 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 10) 40 0) = ⟨plus p.entry 332,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op9b0a4d37 t2
  have pc2 : t2.pc = plus p.entry 336 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) = ⟨plus p.entry 336,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op910042f7 t3
  have pc3 : t3.pc = plus p.entry 340 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 16 false) = ⟨plus p.entry 340,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opf90002f6 t4
  have pc4 : t4.pc = plus p.entry 344 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ptr : reg t4 23 = plus p.arg (rowBase w) := by
    change reg u 19 + u.mem.read64 (reg u 19+8) * 40 + 16 = _
    rw [num,h.ctx]
    exact slotPointer p.arg w room
  have cell : reg t4 23+0 = plus p.arg (rowBase w) := by rw [ptr];simp
  have write : t4.mem.canWrite (reg t4 23+0) 8 = true := by
    rw [cell];change u.mem.canWrite _ _ = _;rw [h.broad.writeable];exact e.contextWrite _ _
      (inside_offset g.buffer (d := rowBase w) (w := 8) (by change _ ≤ 176;omega) (by decide))
  obtain ⟨wide,stored,kept,change,_,value⟩ := tableEffect (n := rowBase w)
    g h.broad h.stored data (by omega) cell (h.handle fd rfl)
  have ev4 : observe t4 (.str .X64 (.gpr 22) (.Offset (.gpr 23) 0)) = ⟨plus p.entry 344,4,Operand.data .bind .linuxArm p (.buffer .write (16+40*w.sockets.length) 8)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,show t4.regs.read 23#5 = plus p.arg (rowBase w) from ptr,rowBase,plus]
  have loc : t5.pc = plus p.entry 348 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxArm p 328 4 (.buffer .read 8 8),cpu .bind .linuxArm p 332 4 .none,cpu .bind .linuxArm p 336 4 .none,cpu .bind .linuxArm p 340 4 .none,cpu .bind .linuxArm p 344 4 (.buffer .write (16+40*w.sockets.length) 8)] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨82,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400669_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨83,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 40 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd280050a_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨84,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op9b0a4d37_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨85,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 16 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910042f7_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨86,by decide⟩
      (.str .X64 (.gpr 22) (.Offset (.gpr 23) 0)) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opf90002f6_eq _ t4 write]
    exact .nil _
  exact ⟨t5,run,⟨wide,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.ctx,h.output,ptr,kept,rowStart g room h.draft.context change count value⟩

theorem stage_copy_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : CopyStart .linux p s u w env fd 360) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxArm p 360 4 (.buffer .read 8 8),cpu .bind .linuxArm p 364 4 (.store 0 8),cpu .bind .linuxArm p 368 4 .none,cpu .bind .linuxArm p 372 4 (.buffer .write 8 8)] t ∧
      IndexReady .linux p s t w env fd 376 := by
  have g := e.geometry
  have count := h.row.count
  have data := h.data
  have num : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx];exact Option.some.inj count
  have grant : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [h.ctx]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8)
      (show 8+8 ≤ 176 by decide) (by decide)))
  let t1 := opf9400669 u
  have pc0 : u.pc = plus p.entry 360 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 360,4,Operand.data .bind .linuxArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 19#5 = p.arg from h.ctx,plus]
  let t2 := opf90002a9 t1
  have pc1 : t1.pc = plus p.entry 364 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) = ⟨plus p.entry 364,4,Operand.data .bind .linuxArm p (.store 0 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,show t1.regs.read 21#5 = p.list from h.output,plus]
  let t3 := op91000529 t2
  have pc2 : t2.pc = plus p.entry 368 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) = ⟨plus p.entry 368,4,Operand.data .bind .linuxArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opf9000669 t3
  have pc3 : t3.pc = plus p.entry 372 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have list : reg t1 21+0 = p.list := by simpa using (show reg t1 21 = p.list from h.output)
  obtain ⟨wide1,stored1,d1,c1,index⟩ := indexEffect g h.broad h.stored data list num
  have indexed := h.row.indexed c1 index
  have addr : reg t3 19+8 = plus p.arg 8 := congrArg (fun x => x+8) h.ctx
  have inc : reg t3 9 = BitVec.ofNat 64 (w.sockets.length+1) := by
    change u.mem.read64 (reg u 19+8)+1 = _
    rw [num,BitVec.ofNat_add];rfl
  obtain ⟨wide,stored,kept,c2,same,value⟩ := tableEffect (n := 8)
    g wide1 stored1 d1 (by decide) addr inc
  have write1 : t1.mem.canWrite (reg t1 21+0) 8 = true := by
    rw [list];change u.mem.canWrite _ _ = _;rw [h.broad.writeable]
    exact e.listWrite _ _ ⟨Nat.le_refl _,Nat.add_le_add_left (show 8 ≤ 40 by decide) _⟩
  have write2 : t3.mem.canWrite (reg t3 19+8) 8 = true := by
    rw [addr];change (u.mem.write64 (reg t1 21+0) (reg t1 9)).canWrite _ _ = _
    erw [wide1.writeable]
    exact e.contextWrite _ _ (inside_offset g.buffer (d := 8) (w := 8)
      (show 8+8 ≤ 176 by decide) (by decide))
  have ev3 : observe t3 (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 372,4,Operand.data .bind .linuxArm p (.buffer .write 8 8)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,show t3.regs.read 19#5 = p.arg from h.ctx,plus]
  have loc : t4.pc = plus p.entry 376 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxArm p 360 4 (.buffer .read 8 8),cpu .bind .linuxArm p 364 4 (.store 0 8),cpu .bind .linuxArm p 368 4 .none,cpu .bind .linuxArm p 372 4 (.buffer .write 8 8)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨90,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400669_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨91,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf90002a9_eq _ t1 write1]
    refine congrStep (bodyStep (t := t2) e wide1 ⟨92,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op91000529_eq _ t2]
    refine congrStep (bodyStep (t := t3) e wide1 ⟨93,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opf9000669_eq _ t3 write2]
    exact .nil _
  exact ⟨t4,run,⟨wide,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.output,kept,indexed.commit c2 same value⟩


theorem stage_publish_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (input : Inputs .macos ((model .macos).reader s) p w) (room : w.sockets.length < 4)
    (h : Positioned .macos p s u 376 rpt (some fd))
    (data : Named .macos p w env u.mem) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 376 4 (.buffer .read 8 8),cpu .bind .macosArm p 380 4 .none,cpu .bind .macosArm p 384 4 .none,cpu .bind .macosArm p 388 4 .none,cpu .bind .macosArm p 392 4 (.buffer .write (16+40*w.sockets.length) 8)] t ∧
      RowReady .macos p s t w env fd 396 := by
  have g := e.geometry
  have count := tableCount (os := .macos) (s := s) (t := u) g h.broad input h.draft.context
  have bounds := rowBounds room
  have num : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx];exact Option.some.inj count
  have grant : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [h.ctx]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8)
      (show 8+8 ≤ 176 by decide) (by decide)))
  let t1 := opf9400669 u
  have pc0 : u.pc = plus p.entry 376 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 376,4,Operand.data .bind .macosArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 19#5 = p.arg from h.ctx,plus]
  let t2 := opd280050a t1
  have pc1 : t1.pc = plus p.entry 380 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 10) 40 0) = ⟨plus p.entry 380,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op9b0a4d37 t2
  have pc2 : t2.pc = plus p.entry 384 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) = ⟨plus p.entry 384,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op910042f7 t3
  have pc3 : t3.pc = plus p.entry 388 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 16 false) = ⟨plus p.entry 388,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opf90002f6 t4
  have pc4 : t4.pc = plus p.entry 392 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ptr : reg t4 23 = plus p.arg (rowBase w) := by
    change reg u 19 + u.mem.read64 (reg u 19+8) * 40 + 16 = _
    rw [num,h.ctx]
    exact slotPointer p.arg w room
  have cell : reg t4 23+0 = plus p.arg (rowBase w) := by rw [ptr];simp
  have write : t4.mem.canWrite (reg t4 23+0) 8 = true := by
    rw [cell];change u.mem.canWrite _ _ = _;rw [h.broad.writeable];exact e.contextWrite _ _
      (inside_offset g.buffer (d := rowBase w) (w := 8) (by change _ ≤ 176;omega) (by decide))
  obtain ⟨wide,stored,kept,change,_,value⟩ := tableEffect (n := rowBase w)
    g h.broad h.stored data (by omega) cell (h.handle fd rfl)
  have ev4 : observe t4 (.str .X64 (.gpr 22) (.Offset (.gpr 23) 0)) = ⟨plus p.entry 392,4,Operand.data .bind .macosArm p (.buffer .write (16+40*w.sockets.length) 8)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,show t4.regs.read 23#5 = plus p.arg (rowBase w) from ptr,rowBase,plus]
  have loc : t5.pc = plus p.entry 396 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 376 4 (.buffer .read 8 8),cpu .bind .macosArm p 380 4 .none,cpu .bind .macosArm p 384 4 .none,cpu .bind .macosArm p 388 4 .none,cpu .bind .macosArm p 392 4 (.buffer .write (16+40*w.sockets.length) 8)] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨94,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400669_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨95,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 40 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd280050a_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨96,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op9b0a4d37_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨97,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 16 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910042f7_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨98,by decide⟩
      (.str .X64 (.gpr 22) (.Offset (.gpr 23) 0)) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opf90002f6_eq _ t4 write]
    exact .nil _
  exact ⟨t5,run,⟨wide,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.ctx,h.output,ptr,kept,rowStart g room h.draft.context change count value⟩

theorem stage_copy_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : CopyStart .macos p s u w env fd 408) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 408 4 (.buffer .read 8 8),cpu .bind .macosArm p 412 4 (.store 0 8),cpu .bind .macosArm p 416 4 .none,cpu .bind .macosArm p 420 4 (.buffer .write 8 8)] t ∧
      IndexReady .macos p s t w env fd 424 := by
  have g := e.geometry
  have count := h.row.count
  have data := h.data
  have num : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx];exact Option.some.inj count
  have grant : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [h.ctx]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8)
      (show 8+8 ≤ 176 by decide) (by decide)))
  let t1 := opf9400669 u
  have pc0 : u.pc = plus p.entry 408 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 408,4,Operand.data .bind .macosArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 19#5 = p.arg from h.ctx,plus]
  let t2 := opf90002a9 t1
  have pc1 : t1.pc = plus p.entry 412 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) = ⟨plus p.entry 412,4,Operand.data .bind .macosArm p (.store 0 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,show t1.regs.read 21#5 = p.list from h.output,plus]
  let t3 := op91000529 t2
  have pc2 : t2.pc = plus p.entry 416 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) = ⟨plus p.entry 416,4,Operand.data .bind .macosArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opf9000669 t3
  have pc3 : t3.pc = plus p.entry 420 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have list : reg t1 21+0 = p.list := by simpa using (show reg t1 21 = p.list from h.output)
  obtain ⟨wide1,stored1,d1,c1,index⟩ := indexEffect g h.broad h.stored data list num
  have indexed := h.row.indexed c1 index
  have addr : reg t3 19+8 = plus p.arg 8 := congrArg (fun x => x+8) h.ctx
  have inc : reg t3 9 = BitVec.ofNat 64 (w.sockets.length+1) := by
    change u.mem.read64 (reg u 19+8)+1 = _
    rw [num,BitVec.ofNat_add];rfl
  obtain ⟨wide,stored,kept,c2,same,value⟩ := tableEffect (n := 8)
    g wide1 stored1 d1 (by decide) addr inc
  have write1 : t1.mem.canWrite (reg t1 21+0) 8 = true := by
    rw [list];change u.mem.canWrite _ _ = _;rw [h.broad.writeable]
    exact e.listWrite _ _ ⟨Nat.le_refl _,Nat.add_le_add_left (show 8 ≤ 40 by decide) _⟩
  have write2 : t3.mem.canWrite (reg t3 19+8) 8 = true := by
    rw [addr];change (u.mem.write64 (reg t1 21+0) (reg t1 9)).canWrite _ _ = _
    erw [wide1.writeable]
    exact e.contextWrite _ _ (inside_offset g.buffer (d := 8) (w := 8)
      (show 8+8 ≤ 176 by decide) (by decide))
  have ev3 : observe t3 (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 420,4,Operand.data .bind .macosArm p (.buffer .write 8 8)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,show t3.regs.read 19#5 = p.arg from h.ctx,plus]
  have loc : t4.pc = plus p.entry 424 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u
      [cpu .bind .macosArm p 408 4 (.buffer .read 8 8),cpu .bind .macosArm p 412 4 (.store 0 8),cpu .bind .macosArm p 416 4 .none,cpu .bind .macosArm p 420 4 (.buffer .write 8 8)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨102,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400669_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨103,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf90002a9_eq _ t1 write1]
    refine congrStep (bodyStep (t := t2) e wide1 ⟨104,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op91000529_eq _ t2]
    refine congrStep (bodyStep (t := t3) e wide1 ⟨105,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opf9000669_eq _ t3 write2]
    exact .nil _
  exact ⟨t4,run,⟨wide,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.output,kept,indexed.commit c2 same value⟩


theorem stage_publish_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (input : Inputs .windows ((model .windows).reader s) p w) (room : w.sockets.length < 4)
    (h : Positioned .windows p s u 356 rpt (some fd))
    (data : Named .windows p w env u.mem) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 356 4 (.buffer .read 8 8),cpu .bind .windowsArm p 360 4 .none,cpu .bind .windowsArm p 364 4 .none,cpu .bind .windowsArm p 368 4 .none,cpu .bind .windowsArm p 372 4 (.buffer .write (16+40*w.sockets.length) 8)] t ∧
      RowReady .windows p s t w env fd 376 := by
  have g := e.geometry
  have count := tableCount (os := .windows) (s := s) (t := u) g h.broad input h.draft.context
  have bounds := rowBounds room
  have num : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx];exact Option.some.inj count
  have grant : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [h.ctx]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8)
      (show 8+8 ≤ 176 by decide) (by decide)))
  let t1 := opf9400669 u
  have pc0 : u.pc = plus p.entry 356 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 356,4,Operand.data .bind .windowsArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 19#5 = p.arg from h.ctx,plus]
  let t2 := opd280050a t1
  have pc1 : t1.pc = plus p.entry 360 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 10) 40 0) = ⟨plus p.entry 360,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op9b0a4d37 t2
  have pc2 : t2.pc = plus p.entry 364 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) = ⟨plus p.entry 364,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op910042f7 t3
  have pc3 : t3.pc = plus p.entry 368 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 16 false) = ⟨plus p.entry 368,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opf90002f6 t4
  have pc4 : t4.pc = plus p.entry 372 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ptr : reg t4 23 = plus p.arg (rowBase w) := by
    change reg u 19 + u.mem.read64 (reg u 19+8) * 40 + 16 = _
    rw [num,h.ctx]
    exact slotPointer p.arg w room
  have cell : reg t4 23+0 = plus p.arg (rowBase w) := by rw [ptr];simp
  have write : t4.mem.canWrite (reg t4 23+0) 8 = true := by
    rw [cell];change u.mem.canWrite _ _ = _;rw [h.broad.writeable];exact e.contextWrite _ _
      (inside_offset g.buffer (d := rowBase w) (w := 8) (by change _ ≤ 176;omega) (by decide))
  obtain ⟨wide,stored,kept,change,_,value⟩ := tableEffect (n := rowBase w)
    g h.broad h.stored data (by omega) cell (h.handle fd rfl)
  have ev4 : observe t4 (.str .X64 (.gpr 22) (.Offset (.gpr 23) 0)) = ⟨plus p.entry 372,4,Operand.data .bind .windowsArm p (.buffer .write (16+40*w.sockets.length) 8)⟩ := by
    simp [observe,pc4,Operand.data,State.readReg64,MemWidth.bytes,show t4.regs.read 23#5 = plus p.arg (rowBase w) from ptr,rowBase,plus]
  have loc : t5.pc = plus p.entry 376 := by
    change t4.pc+4 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 356 4 (.buffer .read 8 8),cpu .bind .windowsArm p 360 4 .none,cpu .bind .windowsArm p 364 4 .none,cpu .bind .windowsArm p 368 4 .none,cpu .bind .windowsArm p 372 4 (.buffer .write (16+40*w.sockets.length) 8)] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨89,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400669_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨90,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 10) 40 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd280050a_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨91,by decide⟩
      (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 10) (.gpr 19)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op9b0a4d37_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨92,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 16 false) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op910042f7_eq _ t3]
    refine congrStep (bodyStep (t := t4) e h.broad ⟨93,by decide⟩
      (.str .X64 (.gpr 22) (.Offset (.gpr 23) 0)) (by rfl) pc4 h.live (by intro h;cases h) ?_) ev4
    rw [opf90002f6_eq _ t4 write]
    exact .nil _
  exact ⟨t5,run,⟨wide,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.ctx,h.output,ptr,kept,rowStart g room h.draft.context change count value⟩

theorem stage_copy_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : CopyStart .windows p s u w env fd 388) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 388 4 (.buffer .read 8 8),cpu .bind .windowsArm p 392 4 (.store 0 8),cpu .bind .windowsArm p 396 4 .none,cpu .bind .windowsArm p 400 4 (.buffer .write 8 8)] t ∧
      IndexReady .windows p s t w env fd 404 := by
  have g := e.geometry
  have count := h.row.count
  have data := h.data
  have num : u.mem.read64 (reg u 19+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx];exact Option.some.inj count
  have grant : u.mem.canRead (reg u 19+8) 8 = true := by
    rw [h.ctx]
    exact h.broad.readable _ _ (e.contextRead _ _ (inside_offset g.buffer (d := 8) (w := 8)
      (show 8+8 ≤ 176 by decide) (by decide)))
  let t1 := opf9400669 u
  have pc0 : u.pc = plus p.entry 388 := h.here
  have ev0 : observe u (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 388,4,Operand.data .bind .windowsArm p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 19#5 = p.arg from h.ctx,plus]
  let t2 := opf90002a9 t1
  have pc1 : t1.pc = plus p.entry 392 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) = ⟨plus p.entry 392,4,Operand.data .bind .windowsArm p (.store 0 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,show t1.regs.read 21#5 = p.list from h.output,plus]
  let t3 := op91000529 t2
  have pc2 : t2.pc = plus p.entry 396 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) = ⟨plus p.entry 396,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opf9000669 t3
  have pc3 : t3.pc = plus p.entry 400 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have list : reg t1 21+0 = p.list := by simpa using (show reg t1 21 = p.list from h.output)
  obtain ⟨wide1,stored1,d1,c1,index⟩ := indexEffect g h.broad h.stored data list num
  have indexed := h.row.indexed c1 index
  have addr : reg t3 19+8 = plus p.arg 8 := congrArg (fun x => x+8) h.ctx
  have inc : reg t3 9 = BitVec.ofNat 64 (w.sockets.length+1) := by
    change u.mem.read64 (reg u 19+8)+1 = _
    rw [num,BitVec.ofNat_add];rfl
  obtain ⟨wide,stored,kept,c2,same,value⟩ := tableEffect (n := 8)
    g wide1 stored1 d1 (by decide) addr inc
  have write1 : t1.mem.canWrite (reg t1 21+0) 8 = true := by
    rw [list];change u.mem.canWrite _ _ = _;rw [h.broad.writeable]
    exact e.listWrite _ _ ⟨Nat.le_refl _,Nat.add_le_add_left (show 8 ≤ 40 by decide) _⟩
  have write2 : t3.mem.canWrite (reg t3 19+8) 8 = true := by
    rw [addr];change (u.mem.write64 (reg t1 21+0) (reg t1 9)).canWrite _ _ = _
    erw [wide1.writeable]
    exact e.contextWrite _ _ (inside_offset g.buffer (d := 8) (w := 8)
      (show 8+8 ≤ 176 by decide) (by decide))
  have ev3 : observe t3 (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) = ⟨plus p.entry 400,4,Operand.data .bind .windowsArm p (.buffer .write 8 8)⟩ := by
    simp [observe,pc3,Operand.data,State.readReg64,MemWidth.bytes,show t3.regs.read 19#5 = p.arg from h.ctx,plus]
  have loc : t4.pc = plus p.entry 404 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsArm p 388 4 (.buffer .read 8 8),cpu .bind .windowsArm p 392 4 (.store 0 8),cpu .bind .windowsArm p 396 4 .none,cpu .bind .windowsArm p 400 4 (.buffer .write 8 8)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨97,by decide⟩
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9400669_eq _ u grant]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨98,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf90002a9_eq _ t1 write1]
    refine congrStep (bodyStep (t := t2) e wide1 ⟨99,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op91000529_eq _ t2]
    refine congrStep (bodyStep (t := t3) e wide1 ⟨100,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 19) 8)) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [opf9000669_eq _ t3 write2]
    exact .nil _
  exact ⟨t4,run,⟨wide,stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,loc,h.output,kept,indexed.commit c2 same value⟩


end Quic.ShellUDP.Bind.ARM64.BindProof
