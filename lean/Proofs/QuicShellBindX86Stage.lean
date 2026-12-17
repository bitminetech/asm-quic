import Proofs.QuicShellBindX86TableOps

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

open Quic.ShellBind (Report)
variable {rpt : Report}

structure RowReady (os : OS) (p : Key) (s t : Cpu) (w : Input)
    (env : Replies) (fd : Word) (loc : Nat) : Prop extends Stable os p s t where
  here : t.rip = plus p.entry loc
  ctx : t.regs.rbx = p.arg
  output : t.regs.r12 = p.list
  slot : t.regs.r14 = plus p.arg (rowBase w)
  data : Named os p w env t.mem
  row : Row p ((model os).reader s) ((model os).reader t) w fd

structure IndexReady (os : OS) (p : Key) (s t : Cpu) (w : Input)
    (env : Replies) (fd : Word) (loc : Nat) : Prop extends Stable os p s t where
  here : t.rip = plus p.entry loc
  output : t.regs.r12 = p.list
  data : Named os p w env t.mem
  row : Committed p ((model os).reader s) ((model os).reader t) w env fd

theorem stage_publish_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (input : Inputs .linux ((model .linux).reader s) p w) (room : w.sockets.length < 4)
    (h : Positioned .linux p s u 323 rpt (some fd))
    (data : Named .linux p w env u.mem) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxX86 p 323 4 (.buffer .read 8 8),cpu .bind .linuxX86 p 327 4 .none,cpu .bind .linuxX86 p 331 5 .none,cpu .bind .linuxX86 p 336 3 (.buffer .write (16+40*w.sockets.length) 8)] t ∧
      RowReady .linux p s t w env fd 339 := by
  have g := e.geometry
  have count := tableCount (os := .linux) (s := s) (t := u) g input h.draft.context
  have bounds := rowBounds room
  have num : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx];exact Option.some.inj count
  let t1 := op488b4308 u
  have pc0 : u.rip = plus p.entry 323 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 323,4,Operand.data .bind .linuxX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.ctx,plus]
  let t2 := op4c6bf028 t1
  have pc1 : t1.rip = plus p.entry 327 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.imulr .q .r14 (.reg .rax) (some 40), 4⟩ = ⟨plus p.entry 327,4,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op4e8d743310 t2
  have pc2 : t2.rip = plus p.entry 331 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .r14 {base := some .rbx, index := some .r14, disp := 16}, 5⟩ = ⟨plus p.entry 331,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op4d892e t3
  have pc3 : t3.rip = plus p.entry 336 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ptr : t3.regs.r14 = plus p.arg (rowBase w) := by
    change u.regs.rbx + (Value.imulPair .q (u.mem.readSize .q (u.regs.rbx+8)) 40).1 + 16 = _
    rw [num,h.ctx]
    exact slotPointer p.arg w room
  have cell : t3.regs.r14+0 = plus p.arg (rowBase w) := by rw [ptr];simp
  obtain ⟨wide,stored,kept,change,_,value⟩ := tableEffect (n := rowBase w)
    g h.broad h.stored data (by omega) cell (h.handle fd rfl)
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .r14}) (.reg .r13), 3⟩ = ⟨plus p.entry 336,3,Operand.data .bind .linuxX86 p (.buffer .write (16+40*w.sockets.length) 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,ptr,rowBase,plus]
  have loc : t4.rip = plus p.entry 339 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxX86 p 323 4 (.buffer .read 8 8),cpu .bind .linuxX86 p 327 4 .none,cpu .bind .linuxX86 p 331 5 .none,cpu .bind .linuxX86 p 336 3 (.buffer .write (16+40*w.sockets.length) 8)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 323 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b4308_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 327 4 (by decide) (by decide) (by decide)
      ⟨.imulr .q .r14 (.reg .rax) (some 40), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4c6bf028_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 331 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r14 {base := some .rbx, index := some .r14, disp := 16}, 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4e8d743310_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 336 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14}) (.reg .r13), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4d892e_eq t3 h.live]
    exact .nil _
  exact ⟨t4,run,⟨wide,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.ctx,h.output,ptr,kept,rowStart g room h.draft.context change count value⟩

theorem stage_copy_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : CopyStart .linux p s u w env fd 352) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxX86 p 352 4 (.buffer .read 8 8),cpu .bind .linuxX86 p 356 4 (.store 0 8),cpu .bind .linuxX86 p 360 3 .none,cpu .bind .linuxX86 p 363 4 (.buffer .write 8 8)] t ∧
      IndexReady .linux p s t w env fd 367 := by
  have g := e.geometry
  have count := h.row.count
  have data := h.data
  have num : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx];exact Option.some.inj count
  let t1 := op488b4308 u
  have pc0 : u.rip = plus p.entry 352 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 352,4,Operand.data .bind .linuxX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.ctx,plus]
  let t2 := op49890424 t1
  have pc1 : t1.rip = plus p.entry 356 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩ = ⟨plus p.entry 356,4,Operand.data .bind .linuxX86 p (.store 0 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t1.regs.r12 = p.list from h.output,plus]
  let t3 := op48ffc0 t2
  have pc2 : t2.rip = plus p.entry 360 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.un .inc .q (.reg .rax), 3⟩ = ⟨plus p.entry 360,3,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op48894308 t3
  have pc3 : t3.rip = plus p.entry 363 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have list : t1.regs.r12+0 = p.list := by simpa using (show t1.regs.r12 = p.list from h.output)
  obtain ⟨wide1,stored1,d1,c1,index⟩ := indexEffect g h.broad h.stored data list num
  have indexed := h.row.indexed c1 index
  have addr : t3.regs.rbx+8 = plus p.arg 8 := congrArg (fun x => x+8) h.ctx
  have inc : t3.regs.rax = BitVec.ofNat 64 (w.sockets.length+1) := by
    change u.mem.readSize .q (u.regs.rbx+8)+1 = _
    rw [num,BitVec.ofNat_add];rfl
  obtain ⟨wide,stored,kept,c2,same,value⟩ := tableEffect (n := 8)
    g wide1 stored1 d1 (by decide) addr inc
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ = ⟨plus p.entry 363,4,Operand.data .bind .linuxX86 p (.buffer .write 8 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t3.regs.rbx = p.arg from h.ctx,plus]
  have loc : t4.rip = plus p.entry 367 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxX86 p 352 4 (.buffer .read 8 8),cpu .bind .linuxX86 p 356 4 (.store 0 8),cpu .bind .linuxX86 p 360 3 .none,cpu .bind .linuxX86 p 363 4 (.buffer .write 8 8)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 352 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b4308_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 356 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op49890424_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e wide1 360 3 (by decide) (by decide) (by decide)
      ⟨.un .inc .q (.reg .rax), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48ffc0_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e wide1 363 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op48894308_eq t3 h.live]
    exact .nil _
  exact ⟨t4,run,⟨wide,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.output,kept,indexed.commit c2 same value⟩


theorem stage_publish_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (input : Inputs .macos ((model .macos).reader s) p w) (room : w.sockets.length < 4)
    (h : Positioned .macos p s u 408 rpt (some fd))
    (data : Named .macos p w env u.mem) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 408 4 (.buffer .read 8 8),cpu .bind .macosX86 p 412 4 .none,cpu .bind .macosX86 p 416 5 .none,cpu .bind .macosX86 p 421 3 (.buffer .write (16+40*w.sockets.length) 8)] t ∧
      RowReady .macos p s t w env fd 424 := by
  have g := e.geometry
  have count := tableCount (os := .macos) (s := s) (t := u) g input h.draft.context
  have bounds := rowBounds room
  have num : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx];exact Option.some.inj count
  let t1 := op488b4308 u
  have pc0 : u.rip = plus p.entry 408 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 408,4,Operand.data .bind .macosX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.ctx,plus]
  let t2 := op4c6bf028 t1
  have pc1 : t1.rip = plus p.entry 412 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.imulr .q .r14 (.reg .rax) (some 40), 4⟩ = ⟨plus p.entry 412,4,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op4e8d743310 t2
  have pc2 : t2.rip = plus p.entry 416 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .r14 {base := some .rbx, index := some .r14, disp := 16}, 5⟩ = ⟨plus p.entry 416,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op4d892e t3
  have pc3 : t3.rip = plus p.entry 421 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ptr : t3.regs.r14 = plus p.arg (rowBase w) := by
    change u.regs.rbx + (Value.imulPair .q (u.mem.readSize .q (u.regs.rbx+8)) 40).1 + 16 = _
    rw [num,h.ctx]
    exact slotPointer p.arg w room
  have cell : t3.regs.r14+0 = plus p.arg (rowBase w) := by rw [ptr];simp
  obtain ⟨wide,stored,kept,change,_,value⟩ := tableEffect (n := rowBase w)
    g h.broad h.stored data (by omega) cell (h.handle fd rfl)
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .r14}) (.reg .r13), 3⟩ = ⟨plus p.entry 421,3,Operand.data .bind .macosX86 p (.buffer .write (16+40*w.sockets.length) 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,ptr,rowBase,plus]
  have loc : t4.rip = plus p.entry 424 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 408 4 (.buffer .read 8 8),cpu .bind .macosX86 p 412 4 .none,cpu .bind .macosX86 p 416 5 .none,cpu .bind .macosX86 p 421 3 (.buffer .write (16+40*w.sockets.length) 8)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 408 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b4308_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 412 4 (by decide) (by decide) (by decide)
      ⟨.imulr .q .r14 (.reg .rax) (some 40), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4c6bf028_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 416 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r14 {base := some .rbx, index := some .r14, disp := 16}, 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4e8d743310_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 421 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14}) (.reg .r13), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4d892e_eq t3 h.live]
    exact .nil _
  exact ⟨t4,run,⟨wide,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.ctx,h.output,ptr,kept,rowStart g room h.draft.context change count value⟩

theorem stage_copy_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : CopyStart .macos p s u w env fd 437) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 437 4 (.buffer .read 8 8),cpu .bind .macosX86 p 441 4 (.store 0 8),cpu .bind .macosX86 p 445 3 .none,cpu .bind .macosX86 p 448 4 (.buffer .write 8 8)] t ∧
      IndexReady .macos p s t w env fd 452 := by
  have g := e.geometry
  have count := h.row.count
  have data := h.data
  have num : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx];exact Option.some.inj count
  let t1 := op488b4308 u
  have pc0 : u.rip = plus p.entry 437 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 437,4,Operand.data .bind .macosX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.ctx,plus]
  let t2 := op49890424 t1
  have pc1 : t1.rip = plus p.entry 441 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩ = ⟨plus p.entry 441,4,Operand.data .bind .macosX86 p (.store 0 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t1.regs.r12 = p.list from h.output,plus]
  let t3 := op48ffc0 t2
  have pc2 : t2.rip = plus p.entry 445 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.un .inc .q (.reg .rax), 3⟩ = ⟨plus p.entry 445,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op48894308 t3
  have pc3 : t3.rip = plus p.entry 448 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have list : t1.regs.r12+0 = p.list := by simpa using (show t1.regs.r12 = p.list from h.output)
  obtain ⟨wide1,stored1,d1,c1,index⟩ := indexEffect g h.broad h.stored data list num
  have indexed := h.row.indexed c1 index
  have addr : t3.regs.rbx+8 = plus p.arg 8 := congrArg (fun x => x+8) h.ctx
  have inc : t3.regs.rax = BitVec.ofNat 64 (w.sockets.length+1) := by
    change u.mem.readSize .q (u.regs.rbx+8)+1 = _
    rw [num,BitVec.ofNat_add];rfl
  obtain ⟨wide,stored,kept,c2,same,value⟩ := tableEffect (n := 8)
    g wide1 stored1 d1 (by decide) addr inc
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ = ⟨plus p.entry 448,4,Operand.data .bind .macosX86 p (.buffer .write 8 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t3.regs.rbx = p.arg from h.ctx,plus]
  have loc : t4.rip = plus p.entry 452 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 437 4 (.buffer .read 8 8),cpu .bind .macosX86 p 441 4 (.store 0 8),cpu .bind .macosX86 p 445 3 .none,cpu .bind .macosX86 p 448 4 (.buffer .write 8 8)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 437 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b4308_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 441 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op49890424_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e wide1 445 3 (by decide) (by decide) (by decide)
      ⟨.un .inc .q (.reg .rax), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48ffc0_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e wide1 448 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op48894308_eq t3 h.live]
    exact .nil _
  exact ⟨t4,run,⟨wide,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.output,kept,indexed.commit c2 same value⟩


theorem stage_publish_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (input : Inputs .windows ((model .windows).reader s) p w) (room : w.sockets.length < 4)
    (h : Positioned .windows p s u 396 rpt (some fd))
    (data : Named .windows p w env u.mem) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 396 4 (.buffer .read 8 8),cpu .bind .windowsX86 p 400 4 .none,cpu .bind .windowsX86 p 404 5 .none,cpu .bind .windowsX86 p 409 3 (.buffer .write (16+40*w.sockets.length) 8)] t ∧
      RowReady .windows p s t w env fd 412 := by
  have g := e.geometry
  have count := tableCount (os := .windows) (s := s) (t := u) g input h.draft.context
  have bounds := rowBounds room
  have num : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx];exact Option.some.inj count
  let t1 := op488b4308 u
  have pc0 : u.rip = plus p.entry 396 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 396,4,Operand.data .bind .windowsX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.ctx,plus]
  let t2 := op4c6bf028 t1
  have pc1 : t1.rip = plus p.entry 400 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.imulr .q .r14 (.reg .rax) (some 40), 4⟩ = ⟨plus p.entry 400,4,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op4e8d743310 t2
  have pc2 : t2.rip = plus p.entry 404 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .r14 {base := some .rbx, index := some .r14, disp := 16}, 5⟩ = ⟨plus p.entry 404,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op4d892e t3
  have pc3 : t3.rip = plus p.entry 409 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ptr : t3.regs.r14 = plus p.arg (rowBase w) := by
    change u.regs.rbx + (Value.imulPair .q (u.mem.readSize .q (u.regs.rbx+8)) 40).1 + 16 = _
    rw [num,h.ctx]
    exact slotPointer p.arg w room
  have cell : t3.regs.r14+0 = plus p.arg (rowBase w) := by rw [ptr];simp
  obtain ⟨wide,stored,kept,change,_,value⟩ := tableEffect (n := rowBase w)
    g h.broad h.stored data (by omega) cell (h.handle fd rfl)
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .r14}) (.reg .r13), 3⟩ = ⟨plus p.entry 409,3,Operand.data .bind .windowsX86 p (.buffer .write (16+40*w.sockets.length) 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,ptr,rowBase,plus]
  have loc : t4.rip = plus p.entry 412 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 396 4 (.buffer .read 8 8),cpu .bind .windowsX86 p 400 4 .none,cpu .bind .windowsX86 p 404 5 .none,cpu .bind .windowsX86 p 409 3 (.buffer .write (16+40*w.sockets.length) 8)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 396 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b4308_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 400 4 (by decide) (by decide) (by decide)
      ⟨.imulr .q .r14 (.reg .rax) (some 40), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4c6bf028_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 404 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r14 {base := some .rbx, index := some .r14, disp := 16}, 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4e8d743310_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 409 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14}) (.reg .r13), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4d892e_eq t3 h.live]
    exact .nil _
  exact ⟨t4,run,⟨wide,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.ctx,h.output,ptr,kept,rowStart g room h.draft.context change count value⟩

theorem stage_copy_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : CopyStart .windows p s u w env fd 426) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 426 4 (.buffer .read 8 8),cpu .bind .windowsX86 p 430 4 (.store 0 8),cpu .bind .windowsX86 p 434 3 .none,cpu .bind .windowsX86 p 437 4 (.buffer .write 8 8)] t ∧
      IndexReady .windows p s t w env fd 441 := by
  have g := e.geometry
  have count := h.row.count
  have data := h.data
  have num : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.ctx];exact Option.some.inj count
  let t1 := op488b4308 u
  have pc0 : u.rip = plus p.entry 426 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 426,4,Operand.data .bind .windowsX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.ctx,plus]
  let t2 := op49890424 t1
  have pc1 : t1.rip = plus p.entry 430 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩ = ⟨plus p.entry 430,4,Operand.data .bind .windowsX86 p (.store 0 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t1.regs.r12 = p.list from h.output,plus]
  let t3 := op48ffc0 t2
  have pc2 : t2.rip = plus p.entry 434 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.un .inc .q (.reg .rax), 3⟩ = ⟨plus p.entry 434,3,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op48894308 t3
  have pc3 : t3.rip = plus p.entry 437 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have list : t1.regs.r12+0 = p.list := by simpa using (show t1.regs.r12 = p.list from h.output)
  obtain ⟨wide1,stored1,d1,c1,index⟩ := indexEffect g h.broad h.stored data list num
  have indexed := h.row.indexed c1 index
  have addr : t3.regs.rbx+8 = plus p.arg 8 := congrArg (fun x => x+8) h.ctx
  have inc : t3.regs.rax = BitVec.ofNat 64 (w.sockets.length+1) := by
    change u.mem.readSize .q (u.regs.rbx+8)+1 = _
    rw [num,BitVec.ofNat_add];rfl
  obtain ⟨wide,stored,kept,c2,same,value⟩ := tableEffect (n := 8)
    g wide1 stored1 d1 (by decide) addr inc
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ = ⟨plus p.entry 437,4,Operand.data .bind .windowsX86 p (.buffer .write 8 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t3.regs.rbx = p.arg from h.ctx,plus]
  have loc : t4.rip = plus p.entry 441 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 426 4 (.buffer .read 8 8),cpu .bind .windowsX86 p 430 4 (.store 0 8),cpu .bind .windowsX86 p 434 3 .none,cpu .bind .windowsX86 p 437 4 (.buffer .write 8 8)] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 426 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b4308_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 430 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r12}) (.reg .rax), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op49890424_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e wide1 434 3 (by decide) (by decide) (by decide)
      ⟨.un .inc .q (.reg .rax), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48ffc0_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e wide1 437 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op48894308_eq t3 h.live]
    exact .nil _
  exact ⟨t4,run,⟨wide,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.output,kept,indexed.commit c2 same value⟩


end Quic.ShellUDP.Bind.X86_64.BindProof
