import Proofs.QuicShellBindX86Scratch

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
variable {r : Report} {d : Option Word}

theorem prime_only_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 127 r d) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxX86 p 127 8 (.frame .write 40 4)] t ∧
      Positioned .linux p s t 135 r d ∧
      intAt t.mem (optPtr .linuxX86 p) = 1 := by
  have g := e.geometry
  have safe : Scratch .linux 40 4 := ⟨by decide,by decide⟩
  have address : u.regs.rsp+40 = optPtr .linuxX86 p := by rw [h.sp];rfl
  let t1 := opc744242801000000 u
  have pc0 : u.rip = plus p.entry 127 := h.here
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rsp, disp := 40}) (.imm 1), 8⟩ = ⟨plus p.entry 127,8,Operand.data .bind .linuxX86 p (.frame .write 40 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .linuxX86 from h.sp,plus]
  have loc : t1.rip = plus p.entry 135 := by
    change u.rip+8 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 127 8 (.frame .write 40 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 127 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, disp := 40}) (.imm 1), 8⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opc744242801000000_eq u h.live]
    exact .nil _
  have frame : MemoryFrame (transient .linux p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .d (u.regs.rsp+40) 1)
    rw [h.sp]
    exact intFrame g safe _ 1
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t1,run,⟨⟨broad,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  exact intValue1 _ _

theorem prime_recv_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 174 r d) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxX86 p 174 8 (.frame .write 40 4)] t ∧
      Positioned .linux p s t 182 r d ∧
      intAt t.mem (optPtr .linuxX86 p) = 4194304 := by
  have g := e.geometry
  have safe : Scratch .linux 40 4 := ⟨by decide,by decide⟩
  have address : u.regs.rsp+40 = optPtr .linuxX86 p := by rw [h.sp];rfl
  let t1 := opc744242800004000 u
  have pc0 : u.rip = plus p.entry 174 := h.here
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rsp, disp := 40}) (.imm 4194304), 8⟩ = ⟨plus p.entry 174,8,Operand.data .bind .linuxX86 p (.frame .write 40 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .linuxX86 from h.sp,plus]
  have loc : t1.rip = plus p.entry 182 := by
    change u.rip+8 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 174 8 (.frame .write 40 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 174 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, disp := 40}) (.imm 4194304), 8⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opc744242800004000_eq u h.live]
    exact .nil _
  have frame : MemoryFrame (transient .linux p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .d (u.regs.rsp+40) 4194304)
    rw [h.sp]
    exact intFrame g safe _ 4194304
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t1,run,⟨⟨broad,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  exact intValue4194304 _ _

theorem prime_name_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 288 r d) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxX86 p 288 8 (.frame .write 32 4)] t ∧
      Positioned .linux p s t 296 r d ∧
      intAt t.mem (lenPtr .linuxX86 p) = 32 := by
  have g := e.geometry
  have safe : Scratch .linux 32 4 := ⟨by decide,by decide⟩
  have address : u.regs.rsp+32 = lenPtr .linuxX86 p := by rw [h.sp];rfl
  let t1 := opc744242020000000 u
  have pc0 : u.rip = plus p.entry 288 := h.here
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rsp, disp := 32}) (.imm 32), 8⟩ = ⟨plus p.entry 288,8,Operand.data .bind .linuxX86 p (.frame .write 32 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .linuxX86 from h.sp,plus]
  have loc : t1.rip = plus p.entry 296 := by
    change u.rip+8 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 288 8 (.frame .write 32 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 288 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, disp := 32}) (.imm 32), 8⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opc744242020000000_eq u h.live]
    exact .nil _
  have frame : MemoryFrame (transient .linux p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .d (u.regs.rsp+32) 32)
    rw [h.sp]
    exact intFrame g safe _ 32
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t1,run,⟨⟨broad,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  exact intValue32 _ _


theorem prime_only_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 231 r d) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 231 8 (.frame .write 40 4)] t ∧
      Positioned .macos p s t 239 r d ∧
      intAt t.mem (optPtr .macosX86 p) = 1 := by
  have g := e.geometry
  have safe : Scratch .macos 40 4 := ⟨by decide,by decide⟩
  have address : u.regs.rsp+40 = optPtr .macosX86 p := by rw [h.sp];rfl
  let t1 := opc744242801000000 u
  have pc0 : u.rip = plus p.entry 231 := h.here
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rsp, disp := 40}) (.imm 1), 8⟩ = ⟨plus p.entry 231,8,Operand.data .bind .macosX86 p (.frame .write 40 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .macosX86 from h.sp,plus]
  have loc : t1.rip = plus p.entry 239 := by
    change u.rip+8 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 231 8 (.frame .write 40 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 231 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, disp := 40}) (.imm 1), 8⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opc744242801000000_eq u h.live]
    exact .nil _
  have frame : MemoryFrame (transient .macos p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .d (u.regs.rsp+40) 1)
    rw [h.sp]
    exact intFrame g safe _ 1
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t1,run,⟨⟨broad,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  exact intValue1 _ _

theorem prime_recv_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 276 r d) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 276 8 (.frame .write 40 4)] t ∧
      Positioned .macos p s t 284 r d ∧
      intAt t.mem (optPtr .macosX86 p) = 4194304 := by
  have g := e.geometry
  have safe : Scratch .macos 40 4 := ⟨by decide,by decide⟩
  have address : u.regs.rsp+40 = optPtr .macosX86 p := by rw [h.sp];rfl
  let t1 := opc744242800004000 u
  have pc0 : u.rip = plus p.entry 276 := h.here
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rsp, disp := 40}) (.imm 4194304), 8⟩ = ⟨plus p.entry 276,8,Operand.data .bind .macosX86 p (.frame .write 40 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .macosX86 from h.sp,plus]
  have loc : t1.rip = plus p.entry 284 := by
    change u.rip+8 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 276 8 (.frame .write 40 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 276 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, disp := 40}) (.imm 4194304), 8⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opc744242800004000_eq u h.live]
    exact .nil _
  have frame : MemoryFrame (transient .macos p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .d (u.regs.rsp+40) 4194304)
    rw [h.sp]
    exact intFrame g safe _ 4194304
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t1,run,⟨⟨broad,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  exact intValue4194304 _ _

theorem prime_name_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 379 r d) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 379 8 (.frame .write 32 4)] t ∧
      Positioned .macos p s t 387 r d ∧
      intAt t.mem (lenPtr .macosX86 p) = 32 := by
  have g := e.geometry
  have safe : Scratch .macos 32 4 := ⟨by decide,by decide⟩
  have address : u.regs.rsp+32 = lenPtr .macosX86 p := by rw [h.sp];rfl
  let t1 := opc744242020000000 u
  have pc0 : u.rip = plus p.entry 379 := h.here
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rsp, disp := 32}) (.imm 32), 8⟩ = ⟨plus p.entry 379,8,Operand.data .bind .macosX86 p (.frame .write 32 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .macosX86 from h.sp,plus]
  have loc : t1.rip = plus p.entry 387 := by
    change u.rip+8 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 379 8 (.frame .write 32 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 379 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, disp := 32}) (.imm 32), 8⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opc744242020000000_eq u h.live]
    exact .nil _
  have frame : MemoryFrame (transient .macos p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .d (u.regs.rsp+32) 32)
    rw [h.sp]
    exact intFrame g safe _ 32
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t1,run,⟨⟨broad,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  exact intValue32 _ _


theorem prime_only_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 203 r d) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 203 8 (.frame .write 84 4)] t ∧
      Positioned .windows p s t 211 r d ∧
      intAt t.mem (optPtr .windowsX86 p) = 1 := by
  have g := e.geometry
  have safe : Scratch .windows 84 4 := ⟨by decide,by decide⟩
  have address : u.regs.rsp+84 = optPtr .windowsX86 p := by rw [h.sp];rfl
  let t1 := opc744245401000000 u
  have pc0 : u.rip = plus p.entry 203 := h.here
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rsp, disp := 84}) (.imm 1), 8⟩ = ⟨plus p.entry 203,8,Operand.data .bind .windowsX86 p (.frame .write 84 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .windowsX86 from h.sp,plus]
  have loc : t1.rip = plus p.entry 211 := by
    change u.rip+8 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 203 8 (.frame .write 84 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 203 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, disp := 84}) (.imm 1), 8⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opc744245401000000_eq u h.live]
    exact .nil _
  have frame : MemoryFrame (transient .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .d (u.regs.rsp+84) 1)
    rw [h.sp]
    exact intFrame g safe _ 1
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t1,run,⟨⟨broad,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  exact intValue1 _ _

theorem prime_recv_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 252 r d) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 252 8 (.frame .write 84 4)] t ∧
      Positioned .windows p s t 260 r d ∧
      intAt t.mem (optPtr .windowsX86 p) = 4194304 := by
  have g := e.geometry
  have safe : Scratch .windows 84 4 := ⟨by decide,by decide⟩
  have address : u.regs.rsp+84 = optPtr .windowsX86 p := by rw [h.sp];rfl
  let t1 := opc744245400004000 u
  have pc0 : u.rip = plus p.entry 252 := h.here
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rsp, disp := 84}) (.imm 4194304), 8⟩ = ⟨plus p.entry 252,8,Operand.data .bind .windowsX86 p (.frame .write 84 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .windowsX86 from h.sp,plus]
  have loc : t1.rip = plus p.entry 260 := by
    change u.rip+8 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 252 8 (.frame .write 84 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 252 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, disp := 84}) (.imm 4194304), 8⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opc744245400004000_eq u h.live]
    exact .nil _
  have frame : MemoryFrame (transient .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .d (u.regs.rsp+84) 4194304)
    rw [h.sp]
    exact intFrame g safe _ 4194304
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t1,run,⟨⟨broad,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  exact intValue4194304 _ _

theorem prime_name_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 366 r d) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 366 8 (.frame .write 80 4)] t ∧
      Positioned .windows p s t 374 r d ∧
      intAt t.mem (lenPtr .windowsX86 p) = 32 := by
  have g := e.geometry
  have safe : Scratch .windows 80 4 := ⟨by decide,by decide⟩
  have address : u.regs.rsp+80 = lenPtr .windowsX86 p := by rw [h.sp];rfl
  let t1 := opc744245020000000 u
  have pc0 : u.rip = plus p.entry 366 := h.here
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rsp, disp := 80}) (.imm 32), 8⟩ = ⟨plus p.entry 366,8,Operand.data .bind .windowsX86 p (.frame .write 80 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .windowsX86 from h.sp,plus]
  have loc : t1.rip = plus p.entry 374 := by
    change u.rip+8 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 366 8 (.frame .write 80 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 366 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, disp := 80}) (.imm 32), 8⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opc744245020000000_eq u h.live]
    exact .nil _
  have frame : MemoryFrame (transient .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .d (u.regs.rsp+80) 32)
    rw [h.sp]
    exact intFrame g safe _ 32
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t1,run,⟨⟨broad,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  exact intValue32 _ _

theorem prime_ioctl_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 142 r d) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 142 8 (.frame .write 84 4)] t ∧
      Positioned .windows p s t 150 r d ∧
      intAt t.mem (optPtr .windowsX86 p) = 1 := by
  have g := e.geometry
  have safe : Scratch .windows 84 4 := ⟨by decide,by decide⟩
  have address : u.regs.rsp+84 = optPtr .windowsX86 p := by rw [h.sp];rfl
  let t1 := opc744245401000000 u
  have pc0 : u.rip = plus p.entry 142 := h.here
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rsp, disp := 84}) (.imm 1), 8⟩ = ⟨plus p.entry 142,8,Operand.data .bind .windowsX86 p (.frame .write 84 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .windowsX86 from h.sp,plus]
  have loc : t1.rip = plus p.entry 150 := by
    change u.rip+8 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 142 8 (.frame .write 84 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 142 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, disp := 84}) (.imm 1), 8⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opc744245401000000_eq u h.live]
    exact .nil _
  have frame : MemoryFrame (transient .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .d (u.regs.rsp+84) 1)
    rw [h.sp]
    exact intFrame g safe _ 1
  obtain ⟨broad,stored,draft⟩ := Positioned.stack g h frame
  refine ⟨t1,run,⟨⟨broad,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft⟩,loc⟩,?_⟩
  rw [← address]
  exact intValue1 _ _


end Quic.ShellUDP.Bind.X86_64.BindProof
