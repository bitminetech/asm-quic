import Proofs.QuicShellBindX86Field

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

theorem store_handle_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 388 r (some fd)) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxX86 p 388 5 (.store 8 8)] t ∧
      Positioned .linux p s t 393 {r with handle := fd} (some fd) := by
  have g := e.geometry
  have address : u.regs.r12+8 = plus p.list (8*1) := by rw [h.output];rfl
  have saved := recordWord g h.toStable (n := 1) (by decide) address
    (x := u.regs.r13) (v := fd) (h.handle fd rfl)
  let t1 := op4d896c2408 u
  have pc0 : u.rip = plus p.entry 388 := h.here
  have ev0 : observe u ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .r13), 5⟩ = ⟨plus p.entry 388,5,Operand.data .bind .linuxX86 p (.store 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.output,plus]
  have loc : t1.rip = plus p.entry 393 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 388 5 (.store 8 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 388 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .r13), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4d896c2408_eq u h.live]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  exact Draft.handleWrite h.draft saved.field

theorem store_close_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 403 r d) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxX86 p 403 5 (.store 16 8)] t ∧
      Positioned .linux p s t 408 {r with close := u.regs.rax} d := by
  have g := e.geometry
  have address : u.regs.r12+16 = plus p.list (8*2) := by rw [h.output];rfl
  have saved := recordWord g h.toStable (n := 2) (by decide) address
    (x := (u.regs.rax)) (v := u.regs.rax) rfl
  let t1 := op4989442410 u
  have pc0 : u.rip = plus p.entry 403 := h.here
  have ev0 : observe u ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩ = ⟨plus p.entry 403,5,Operand.data .bind .linuxX86 p (.store 16 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.output,plus]
  have loc : t1.rip = plus p.entry 408 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 403 5 (.store 16 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 403 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4989442410_eq u h.live]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  exact Draft.closeWrite h.draft saved.field


theorem store_handle_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 473 r (some fd)) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosX86 p 473 5 (.store 8 8)] t ∧
      Positioned .macos p s t 478 {r with handle := fd} (some fd) := by
  have g := e.geometry
  have address : u.regs.r12+8 = plus p.list (8*1) := by rw [h.output];rfl
  have saved := recordWord g h.toStable (n := 1) (by decide) address
    (x := u.regs.r13) (v := fd) (h.handle fd rfl)
  let t1 := op4d896c2408 u
  have pc0 : u.rip = plus p.entry 473 := h.here
  have ev0 : observe u ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .r13), 5⟩ = ⟨plus p.entry 473,5,Operand.data .bind .macosX86 p (.store 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.output,plus]
  have loc : t1.rip = plus p.entry 478 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 473 5 (.store 8 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 473 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .r13), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4d896c2408_eq u h.live]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  exact Draft.handleWrite h.draft saved.field

theorem store_close_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 486 r d) (zero : r.close = 0) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosX86 p 486 5 (.store 16 4)] t ∧
      Positioned .macos p s t 491 {r with close := ((u.regs.rax).setWidth 32).zeroExtend 64} d := by
  have g := e.geometry
  have address : u.regs.r12+16 = plus p.list (8*2) := by rw [h.output];rfl
  have wasZero : u.mem.readSize .q (u.regs.r12+16) = 0 := by
    rw [h.output,← zero]
    exact Option.some.inj h.draft.close
  have saved := recordLow g h.toStable (n := 2) (by decide) address wasZero (Value.trunc .d u.regs.rax)
  have val : ((Value.trunc .d u.regs.rax).setWidth 32).zeroExtend 64 = ((u.regs.rax).setWidth 32).zeroExtend 64 := by
    rw [truncD];simp
  let t1 := op4189442410 u
  have pc0 : u.rip = plus p.entry 486 := h.here
  have ev0 : observe u ⟨.mov .d (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩ = ⟨plus p.entry 486,5,Operand.data .bind .macosX86 p (.store 16 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.output,plus]
  have loc : t1.rip = plus p.entry 491 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 486 5 (.store 16 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 486 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4189442410_eq u h.live]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  rw [← val]
  exact Draft.closeWrite h.draft saved.field


theorem store_started_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 86 r d) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsX86 p 86 9 (.store 32 8)] t ∧
      Positioned .windows p s t 95 {r with started := 1} d := by
  have g := e.geometry
  have address : u.regs.r12+32 = plus p.list (8*4) := by rw [h.output];rfl
  have saved := recordWord g h.toStable (n := 4) (by decide) address
    (x := 1) (v := 1) rfl
  let t1 := op49c744242001000000 u
  have pc0 : u.rip = plus p.entry 86 := h.here
  have ev0 : observe u ⟨.mov .q (.mem {base := some .r12, disp := 32}) (.imm 1), 9⟩ = ⟨plus p.entry 86,9,Operand.data .bind .windowsX86 p (.store 32 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.output,plus]
  have loc : t1.rip = plus p.entry 95 := by
    change u.rip+9 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 86 9 (.store 32 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 86 9 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r12, disp := 32}) (.imm 1), 9⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op49c744242001000000_eq u h.live]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  exact Draft.startedWrite h.draft saved.field

theorem store_cleanup_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 486 r d) (zero : r.cleanup = 0) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsX86 p 486 5 (.store 24 4)] t ∧
      Positioned .windows p s t 491 {r with cleanup := ((u.regs.rax).setWidth 32).zeroExtend 64} d := by
  have g := e.geometry
  have address : u.regs.r12+24 = plus p.list (8*3) := by rw [h.output];rfl
  have wasZero : u.mem.readSize .q (u.regs.r12+24) = 0 := by
    rw [h.output,← zero]
    exact Option.some.inj h.draft.cleanup
  have saved := recordLow g h.toStable (n := 3) (by decide) address wasZero (Value.trunc .d u.regs.rax)
  have val : ((Value.trunc .d u.regs.rax).setWidth 32).zeroExtend 64 = ((u.regs.rax).setWidth 32).zeroExtend 64 := by
    rw [truncD];simp
  let t1 := op4189442418 u
  have pc0 : u.rip = plus p.entry 486 := h.here
  have ev0 : observe u ⟨.mov .d (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩ = ⟨plus p.entry 486,5,Operand.data .bind .windowsX86 p (.store 24 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.output,plus]
  have loc : t1.rip = plus p.entry 491 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 486 5 (.store 24 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 486 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .r12, disp := 24}) (.reg .rax), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4189442418_eq u h.live]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  rw [← val]
  exact Draft.cleanupWrite h.draft saved.field

theorem store_handle_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 463 r (some fd)) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsX86 p 463 5 (.store 8 8)] t ∧
      Positioned .windows p s t 468 {r with handle := fd} (some fd) := by
  have g := e.geometry
  have address : u.regs.r12+8 = plus p.list (8*1) := by rw [h.output];rfl
  have saved := recordWord g h.toStable (n := 1) (by decide) address
    (x := u.regs.r13) (v := fd) (h.handle fd rfl)
  let t1 := op4d896c2408 u
  have pc0 : u.rip = plus p.entry 463 := h.here
  have ev0 : observe u ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .r13), 5⟩ = ⟨plus p.entry 463,5,Operand.data .bind .windowsX86 p (.store 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.output,plus]
  have loc : t1.rip = plus p.entry 468 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 463 5 (.store 8 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 463 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r12, disp := 8}) (.reg .r13), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4d896c2408_eq u h.live]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  exact Draft.handleWrite h.draft saved.field

theorem store_close_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 476 r d) (zero : r.close = 0) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsX86 p 476 5 (.store 16 4)] t ∧
      Positioned .windows p s t 481 {r with close := ((u.regs.rax).setWidth 32).zeroExtend 64} d := by
  have g := e.geometry
  have address : u.regs.r12+16 = plus p.list (8*2) := by rw [h.output];rfl
  have wasZero : u.mem.readSize .q (u.regs.r12+16) = 0 := by
    rw [h.output,← zero]
    exact Option.some.inj h.draft.close
  have saved := recordLow g h.toStable (n := 2) (by decide) address wasZero (Value.trunc .d u.regs.rax)
  have val : ((Value.trunc .d u.regs.rax).setWidth 32).zeroExtend 64 = ((u.regs.rax).setWidth 32).zeroExtend 64 := by
    rw [truncD];simp
  let t1 := op4189442410 u
  have pc0 : u.rip = plus p.entry 476 := h.here
  have ev0 : observe u ⟨.mov .d (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩ = ⟨plus p.entry 476,5,Operand.data .bind .windowsX86 p (.store 16 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.output,plus]
  have loc : t1.rip = plus p.entry 481 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 476 5 (.store 16 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 476 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .r12, disp := 16}) (.reg .rax), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4189442410_eq u h.live]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  rw [← val]
  exact Draft.closeWrite h.draft saved.field


end Quic.ShellUDP.Bind.X86_64.BindProof
