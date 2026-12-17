import Proofs.QuicShellBindARM64Field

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

theorem store_handle_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 396 r (some fd)) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxArm p 396 4 (.store 8 8)] t ∧
      Positioned .linux p s t 400 {r with handle := fd} (some fd) := by
  have g := e.geometry
  have address : reg u 21+8 = plus p.list (8*1) := by rw [h.output];rfl
  have grant : u.mem.canWrite (reg u 21+8) 8 = true := by
    rw [address]
    exact (h.broad.writeable _ _).trans (e.listWrite _ _ (inside_offset g.part
      (d := 8*1) (w := 8) (show 8*1+8 ≤ 40 by decide) (by decide)))
  have saved := recordWord g h.toStable (n := 1) (by decide) address
    (x := (reg u 22)) (v := fd) (h.handle fd rfl)
  let t1 := opf90006b6 u
  have pc0 : u.pc = plus p.entry 396 := h.here
  have ev0 : observe u (.str .X64 (.gpr 22) (.Offset (.gpr 21) 8)) = ⟨plus p.entry 396,4,Operand.data .bind .linuxArm p (.store 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 21#5 = p.list from h.output,plus]
  have loc : t1.pc = plus p.entry 400 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 396 4 (.store 8 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨99,by decide⟩
      (.str .X64 (.gpr 22) (.Offset (.gpr 21) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf90006b6_eq _ u grant]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  exact Draft.handleWrite h.draft saved.field

theorem store_close_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : Positioned .linux p s u 412 r d) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxArm p 412 4 (.store 16 8)] t ∧
      Positioned .linux p s t 416 {r with close := reg u 0} d := by
  have g := e.geometry
  have address : reg u 21+16 = plus p.list (8*2) := by rw [h.output];rfl
  have grant : u.mem.canWrite (reg u 21+16) 8 = true := by
    rw [address]
    exact (h.broad.writeable _ _).trans (e.listWrite _ _ (inside_offset g.part
      (d := 8*2) (w := 8) (show 8*2+8 ≤ 40 by decide) (by decide)))
  have saved := recordWord g h.toStable (n := 2) (by decide) address
    (x := (reg u 0)) (v := reg u 0) rfl
  let t1 := opf9000aa0 u
  have pc0 : u.pc = plus p.entry 412 := h.here
  have ev0 : observe u (.str .X64 (.gpr 0) (.Offset (.gpr 21) 16)) = ⟨plus p.entry 412,4,Operand.data .bind .linuxArm p (.store 16 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 21#5 = p.list from h.output,plus]
  have loc : t1.pc = plus p.entry 416 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxArm p 412 4 (.store 16 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨103,by decide⟩
      (.str .X64 (.gpr 0) (.Offset (.gpr 21) 16)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9000aa0_eq _ u grant]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  exact Draft.closeWrite h.draft saved.field


theorem store_handle_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 444 r (some fd)) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosArm p 444 4 (.store 8 8)] t ∧
      Positioned .macos p s t 448 {r with handle := fd} (some fd) := by
  have g := e.geometry
  have address : reg u 21+8 = plus p.list (8*1) := by rw [h.output];rfl
  have grant : u.mem.canWrite (reg u 21+8) 8 = true := by
    rw [address]
    exact (h.broad.writeable _ _).trans (e.listWrite _ _ (inside_offset g.part
      (d := 8*1) (w := 8) (show 8*1+8 ≤ 40 by decide) (by decide)))
  have saved := recordWord g h.toStable (n := 1) (by decide) address
    (x := (reg u 22)) (v := fd) (h.handle fd rfl)
  let t1 := opf90006b6 u
  have pc0 : u.pc = plus p.entry 444 := h.here
  have ev0 : observe u (.str .X64 (.gpr 22) (.Offset (.gpr 21) 8)) = ⟨plus p.entry 444,4,Operand.data .bind .macosArm p (.store 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 21#5 = p.list from h.output,plus]
  have loc : t1.pc = plus p.entry 448 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 444 4 (.store 8 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨111,by decide⟩
      (.str .X64 (.gpr 22) (.Offset (.gpr 21) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf90006b6_eq _ u grant]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  exact Draft.handleWrite h.draft saved.field

theorem store_close_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 456 r d) (zero : r.close = 0) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosArm p 456 4 (.store 16 4)] t ∧
      Positioned .macos p s t 460 {r with close := ((reg u 0).setWidth 32).zeroExtend 64} d := by
  have g := e.geometry
  have address : reg u 21+16 = plus p.list (8*2) := by rw [h.output];rfl
  have grant : u.mem.canWrite (reg u 21+16) 4 = true := by
    rw [address]
    exact (h.broad.writeable _ _).trans (e.listWrite _ _ (inside_offset g.part
      (d := 8*2) (w := 4) (show 8*2+4 ≤ 40 by decide) (by decide)))
  have wasZero : u.mem.read64 (reg u 21+16) = 0 := by
    rw [h.output,← zero]
    exact Option.some.inj h.draft.close
  have saved := recordLow g h.toStable (n := 2) (by decide) address wasZero (reg u 0)
  let t1 := opb90012a0 u
  have pc0 : u.pc = plus p.entry 456 := h.here
  have ev0 : observe u (.str .W32 (.gpr 0) (.Offset (.gpr 21) 16)) = ⟨plus p.entry 456,4,Operand.data .bind .macosArm p (.store 16 4)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 21#5 = p.list from h.output,plus]
  have loc : t1.pc = plus p.entry 460 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosArm p 456 4 (.store 16 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨114,by decide⟩
      (.str .W32 (.gpr 0) (.Offset (.gpr 21) 16)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb90012a0_eq _ u grant]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  exact Draft.closeWrite h.draft saved.field


theorem store_started_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 88 r d) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsArm p 88 4 .none,cpu .bind .windowsArm p 92 4 (.store 32 8)] t ∧
      Positioned .windows p s t 96 {r with started := 1} d := by
  have g := e.geometry
  have address : reg u 21+32 = plus p.list (8*4) := by rw [h.output];rfl
  have grant : u.mem.canWrite (reg u 21+32) 8 = true := by
    rw [address]
    exact (h.broad.writeable _ _).trans (e.listWrite _ _ (inside_offset g.part
      (d := 8*4) (w := 8) (show 8*4+8 ≤ 40 by decide) (by decide)))
  have saved := recordWord g h.toStable (n := 4) (by decide) address
    (x := 1) (v := 1) rfl
  let t1 := opd2800029 u
  have pc0 : u.pc = plus p.entry 88 := h.here
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 9) 1 0) = ⟨plus p.entry 88,4,Operand.data .bind .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opf90012a9 t1
  have pc1 : t1.pc = plus p.entry 92 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.str .X64 (.gpr 9) (.Offset (.gpr 21) 32)) = ⟨plus p.entry 92,4,Operand.data .bind .windowsArm p (.store 32 8)⟩ := by
    simp [observe,pc1,Operand.data,State.readReg64,MemWidth.bytes,show t1.regs.read 21#5 = p.list from h.output,plus]
  have loc : t2.pc = plus p.entry 96 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 88 4 .none,cpu .bind .windowsArm p 92 4 (.store 32 8)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨22,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 9) 1 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800029_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨23,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 21) 32)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opf90012a9_eq _ t1 grant]
    exact .nil _
  refine ⟨t2,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  exact Draft.startedWrite h.draft saved.field

theorem store_cleanup_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 444 r d) (zero : r.cleanup = 0) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsArm p 444 4 (.store 24 4)] t ∧
      Positioned .windows p s t 448 {r with cleanup := ((reg u 0).setWidth 32).zeroExtend 64} d := by
  have g := e.geometry
  have address : reg u 21+24 = plus p.list (8*3) := by rw [h.output];rfl
  have grant : u.mem.canWrite (reg u 21+24) 4 = true := by
    rw [address]
    exact (h.broad.writeable _ _).trans (e.listWrite _ _ (inside_offset g.part
      (d := 8*3) (w := 4) (show 8*3+4 ≤ 40 by decide) (by decide)))
  have wasZero : u.mem.read64 (reg u 21+24) = 0 := by
    rw [h.output,← zero]
    exact Option.some.inj h.draft.cleanup
  have saved := recordLow g h.toStable (n := 3) (by decide) address wasZero (reg u 0)
  let t1 := opb9001aa0 u
  have pc0 : u.pc = plus p.entry 444 := h.here
  have ev0 : observe u (.str .W32 (.gpr 0) (.Offset (.gpr 21) 24)) = ⟨plus p.entry 444,4,Operand.data .bind .windowsArm p (.store 24 4)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 21#5 = p.list from h.output,plus]
  have loc : t1.pc = plus p.entry 448 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 444 4 (.store 24 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨111,by decide⟩
      (.str .W32 (.gpr 0) (.Offset (.gpr 21) 24)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb9001aa0_eq _ u grant]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  exact Draft.cleanupWrite h.draft saved.field

theorem store_handle_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 424 r (some fd)) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsArm p 424 4 (.store 8 8)] t ∧
      Positioned .windows p s t 428 {r with handle := fd} (some fd) := by
  have g := e.geometry
  have address : reg u 21+8 = plus p.list (8*1) := by rw [h.output];rfl
  have grant : u.mem.canWrite (reg u 21+8) 8 = true := by
    rw [address]
    exact (h.broad.writeable _ _).trans (e.listWrite _ _ (inside_offset g.part
      (d := 8*1) (w := 8) (show 8*1+8 ≤ 40 by decide) (by decide)))
  have saved := recordWord g h.toStable (n := 1) (by decide) address
    (x := (reg u 22)) (v := fd) (h.handle fd rfl)
  let t1 := opf90006b6 u
  have pc0 : u.pc = plus p.entry 424 := h.here
  have ev0 : observe u (.str .X64 (.gpr 22) (.Offset (.gpr 21) 8)) = ⟨plus p.entry 424,4,Operand.data .bind .windowsArm p (.store 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 21#5 = p.list from h.output,plus]
  have loc : t1.pc = plus p.entry 428 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 424 4 (.store 8 8)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨106,by decide⟩
      (.str .X64 (.gpr 22) (.Offset (.gpr 21) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf90006b6_eq _ u grant]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  exact Draft.handleWrite h.draft saved.field

theorem store_close_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 436 r d) (zero : r.close = 0) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsArm p 436 4 (.store 16 4)] t ∧
      Positioned .windows p s t 440 {r with close := ((reg u 0).setWidth 32).zeroExtend 64} d := by
  have g := e.geometry
  have address : reg u 21+16 = plus p.list (8*2) := by rw [h.output];rfl
  have grant : u.mem.canWrite (reg u 21+16) 4 = true := by
    rw [address]
    exact (h.broad.writeable _ _).trans (e.listWrite _ _ (inside_offset g.part
      (d := 8*2) (w := 4) (show 8*2+4 ≤ 40 by decide) (by decide)))
  have wasZero : u.mem.read64 (reg u 21+16) = 0 := by
    rw [h.output,← zero]
    exact Option.some.inj h.draft.close
  have saved := recordLow g h.toStable (n := 2) (by decide) address wasZero (reg u 0)
  let t1 := opb90012a0 u
  have pc0 : u.pc = plus p.entry 436 := h.here
  have ev0 : observe u (.str .W32 (.gpr 0) (.Offset (.gpr 21) 16)) = ⟨plus p.entry 436,4,Operand.data .bind .windowsArm p (.store 16 4)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes,show u.regs.read 21#5 = p.list from h.output,plus]
  have loc : t1.pc = plus p.entry 440 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsArm p 436 4 (.store 16 4)] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨109,by decide⟩
      (.str .W32 (.gpr 0) (.Offset (.gpr 21) 16)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb90012a0_eq _ u grant]
    exact .nil _
  refine ⟨t1,run,⟨⟨saved.broad,saved.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,
    ⟨h.ctx,h.input,h.output,h.handle,?_⟩,loc⟩⟩
  exact Draft.closeWrite h.draft saved.field


end Quic.ShellUDP.Bind.ARM64.BindProof
