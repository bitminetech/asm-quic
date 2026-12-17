import Proofs.QuicShellCloseARM64Record

namespace Quic.ShellClose.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false

theorem store_linux {l : Load .linuxArm} (e : Loaded .linux l p s)
    (h : Active .linux p s n i k u)
    (hi : i < n) (small : i < 4)
    (start : u.pc = plus p.entry 56) {v : Word} (answer : reg u 0 = v) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .linuxArm p i 56 4 (.slot .write 8 8)] t ∧
    Active .linux p s n i k t ∧ Local .linux p i u.mem t.mem ∧
    t.pc = plus p.entry 60 ∧ t.mem.read64 (output p i) = v := by
  have g := e.geometry
  have broad := h.broad
  have address : reg u 21+8 = output p i := by
    rw [h.cursor];exact outEq p i
  have room : inside p.context (output p i) 8 := outRoom g small
  have room' : inside (p.report (profile .linux) i) (output p i) 8 := by
    simp only [inside,Key.report,outEq,profile,platform,if_true,if_false,reduceCtorEq]
    skip
    omega
  have permit : u.mem.canWrite (reg u 21+8) 8 = true := by
    rw [address,MemoryFrame.writeable broad];exact e.contextWrite _ _ room
  let t1 := opf90006a0 u
  have pc0 : u.pc = plus p.entry 56 := start
  have ev0 : observe u (.str .X64 (.gpr 0) (.Offset (.gpr 21) 8)) = ⟨plus p.entry 56,4,Operand.data .linuxArm p i (.slot .write 8 8)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes]
    change reg u 21+8 = plus p.ctx (16+40*i+8)
    rw [h.cursor];simp [Key.slot,plus,BitVec.add_assoc,BitVec.ofNat_add]
  have written : t1.mem = u.mem.write64 (output p i) v := by
    change u.mem.write64 (reg u 21+8) (reg u 0) = _
    rw [address,answer]
  have mem : MemoryFrame (fun x => ∃ j < 8, x = output p i+BitVec.ofNat 64 j) u.mem t1.mem := by
    rw [written];exact MemoryFrame.word _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
  obtain ⟨active,localMem⟩ := Active.store (t := t1) g h hi small room room' mem h.live
    rfl rfl rfl rfl
  have following : t1.pc = plus p.entry 60 := by
    change u.pc+4 = _
    rw [start];simp [plus,BitVec.add_assoc]
  refine ⟨t1,?_,active,localMem,following,?_⟩
  rotate_left
  · rw [written];exact Quic.StreamCredit.ARM64.read64_write64 _ _ _
  refine congrStep (bodyStep (t := u) e broad ⟨14,by decide⟩
    (.str .X64 (.gpr 0) (.Offset (.gpr 21) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [opf90006a0_eq _ u permit]
  exact .nil _

theorem store_macos {l : Load .macosArm} (e : Loaded .macos l p s)
    (h : Active .macos p s n i k u)
    (hi : i < n) (small : i < 4)
    (start : u.pc = plus p.entry 52) {v : Word} (answer : reg u 0 = v) :
    ∃ t, Segment (engine .macos p) p.ret u [cpu .macosArm p i 52 4 (.slot .write 8 4)] t ∧
    Active .macos p s n i k t ∧ Local .macos p i u.mem t.mem ∧
    t.pc = plus p.entry 56 ∧ half t.mem (output p i) = v.setWidth 32 := by
  have g := e.geometry
  have broad := h.broad
  have address : reg u 21+8 = output p i := by
    rw [h.cursor];exact outEq p i
  have room : inside p.context (output p i) 4 := by
    obtain ⟨a,b⟩ := outRoom g small
    exact ⟨a,by omega⟩
  have room' : inside (p.report (profile .macos) i) (output p i) 4 := by
    simp only [inside,Key.report,outEq,profile,platform,if_true,if_false,reduceCtorEq]
    skip
    omega
  have permit : u.mem.canWrite (reg u 21+8) 4 = true := by
    rw [address,MemoryFrame.writeable broad];exact e.contextWrite _ _ room
  let t1 := opb9000aa0 u
  have pc0 : u.pc = plus p.entry 52 := start
  have ev0 : observe u (.str .W32 (.gpr 0) (.Offset (.gpr 21) 8)) = ⟨plus p.entry 52,4,Operand.data .macosArm p i (.slot .write 8 4)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes]
    change reg u 21+8 = plus p.ctx (16+40*i+8)
    rw [h.cursor];simp [Key.slot,plus,BitVec.add_assoc,BitVec.ofNat_add]
  have written : t1.mem = u.mem.write32 (output p i) (v.setWidth 32) := by
    change u.mem.write32 (reg u 21+8) ((reg u 0).setWidth 32) = _
    rw [address,answer]
  have mem : MemoryFrame (fun x => ∃ j < 4, x = output p i+BitVec.ofNat 64 j) u.mem t1.mem := by
    rw [written];exact halfFrame _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
  obtain ⟨active,localMem⟩ := Active.store (t := t1) g h hi small room room' mem h.live
    rfl rfl rfl rfl
  have following : t1.pc = plus p.entry 56 := by
    change u.pc+4 = _
    rw [start];simp [plus,BitVec.add_assoc]
  refine ⟨t1,?_,active,localMem,following,?_⟩
  rotate_left
  · rw [written,halfWrite]
  refine congrStep (bodyStep (t := u) e broad ⟨13,by decide⟩
    (.str .W32 (.gpr 0) (.Offset (.gpr 21) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [opb9000aa0_eq _ u permit]
  exact .nil _

theorem store_windows {l : Load .windowsArm} (e : Loaded .windows l p s)
    (h : Active .windows p s n i k u)
    (hi : i < n) (small : i < 4)
    (start : u.pc = plus p.entry 52) {v : Word} (answer : reg u 0 = v) :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .windowsArm p i 52 4 (.slot .write 8 4)] t ∧
    Active .windows p s n i k t ∧ Local .windows p i u.mem t.mem ∧
    t.pc = plus p.entry 56 ∧ half t.mem (output p i) = v.setWidth 32 := by
  have g := e.geometry
  have broad := h.broad
  have address : reg u 21+8 = output p i := by
    rw [h.cursor];exact outEq p i
  have room : inside p.context (output p i) 4 := by
    obtain ⟨a,b⟩ := outRoom g small
    exact ⟨a,by omega⟩
  have room' : inside (p.report (profile .windows) i) (output p i) 4 := by
    simp only [inside,Key.report,outEq,profile,platform,if_true,if_false,reduceCtorEq]
    skip
    omega
  have permit : u.mem.canWrite (reg u 21+8) 4 = true := by
    rw [address,MemoryFrame.writeable broad];exact e.contextWrite _ _ room
  let t1 := opb9000aa0 u
  have pc0 : u.pc = plus p.entry 52 := start
  have ev0 : observe u (.str .W32 (.gpr 0) (.Offset (.gpr 21) 8)) = ⟨plus p.entry 52,4,Operand.data .windowsArm p i (.slot .write 8 4)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes]
    change reg u 21+8 = plus p.ctx (16+40*i+8)
    rw [h.cursor];simp [Key.slot,plus,BitVec.add_assoc,BitVec.ofNat_add]
  have written : t1.mem = u.mem.write32 (output p i) (v.setWidth 32) := by
    change u.mem.write32 (reg u 21+8) ((reg u 0).setWidth 32) = _
    rw [address,answer]
  have mem : MemoryFrame (fun x => ∃ j < 4, x = output p i+BitVec.ofNat 64 j) u.mem t1.mem := by
    rw [written];exact halfFrame _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
  obtain ⟨active,localMem⟩ := Active.store (t := t1) g h hi small room room' mem h.live
    rfl rfl rfl rfl
  have following : t1.pc = plus p.entry 56 := by
    change u.pc+4 = _
    rw [start];simp [plus,BitVec.add_assoc]
  refine ⟨t1,?_,active,localMem,following,?_⟩
  rotate_left
  · rw [written,halfWrite]
  refine congrStep (bodyStep (t := u) e broad ⟨13,by decide⟩
    (.str .W32 (.gpr 0) (.Offset (.gpr 21) 8)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [opb9000aa0_eq _ u permit]
  exact .nil _

theorem store_windows_cleanup {l : Load .windowsArm} (e : Loaded .windows l p s)
    (h : Active .windows p s n i k u)
    (hi : i < n) (small : i < 4)
    (start : u.pc = plus p.entry 60) {v : Word} (answer : reg u 0 = v) :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .windowsArm p i 60 4 (.slot .write 12 4)] t ∧
    Active .windows p s n i k t ∧ Local .windows p i u.mem t.mem ∧
    t.pc = plus p.entry 64 ∧ half t.mem (output p i+4) = v.setWidth 32 ∧
    half t.mem (output p i) = half u.mem (output p i) := by
  have g := e.geometry
  have broad := h.broad
  have address : reg u 21+12 = output p i+4 := by
    rw [h.cursor];exact outHigh p i
  have room : inside p.context (output p i+4) 4 := upperRoom g small
  have room' : inside (p.report (profile .windows) i) (output p i+4) 4 := by
    simp only [inside,Key.report,outEq,profile,platform,if_true,if_false,reduceCtorEq]
    rw [upperNat g small]
    omega
  have permit : u.mem.canWrite (reg u 21+12) 4 = true := by
    rw [address,MemoryFrame.writeable broad];exact e.contextWrite _ _ room
  let t1 := opb9000ea0 u
  have pc0 : u.pc = plus p.entry 60 := start
  have ev0 : observe u (.str .W32 (.gpr 0) (.Offset (.gpr 21) 12)) = ⟨plus p.entry 60,4,Operand.data .windowsArm p i (.slot .write 12 4)⟩ := by
    simp [observe,pc0,Operand.data,State.readReg64,MemWidth.bytes]
    change reg u 21+12 = plus p.ctx (16+40*i+12)
    rw [h.cursor];simp [Key.slot,plus,BitVec.add_assoc,BitVec.ofNat_add]
  have written : t1.mem = u.mem.write32 (output p i+4) (v.setWidth 32) := by
    change u.mem.write32 (reg u 21+12) ((reg u 0).setWidth 32) = _
    rw [address,answer]
  have mem : MemoryFrame (fun x => ∃ j < 4, x = output p i+4+BitVec.ofNat 64 j) u.mem t1.mem := by
    rw [written];exact halfFrame _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
  obtain ⟨active,localMem⟩ := Active.store (t := t1) g h hi small room room' mem h.live
    rfl rfl rfl rfl
  have following : t1.pc = plus p.entry 64 := by
    change u.pc+4 = _
    rw [start];simp [plus,BitVec.add_assoc]
  refine ⟨t1,?_,active,localMem,following,?_⟩
  rotate_left
  · refine ⟨?_,preserveLow _ mem⟩
    rw [written,halfWrite]
  refine congrStep (bodyStep (t := u) e broad ⟨15,by decide⟩
    (.str .W32 (.gpr 0) (.Offset (.gpr 21) 12)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
  rw [opb9000ea0_eq _ u permit]
  exact .nil _


end Quic.ShellClose.ARM64
