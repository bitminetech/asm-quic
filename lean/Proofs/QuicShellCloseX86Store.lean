import Proofs.QuicShellCloseX86Record

namespace Quic.ShellClose.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 4000000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false

theorem store_linux {l : Load .linuxX86} (e : Loaded .linux l p s)
    (h : Active .linux p s n i k u)
    (hi : i < n) (small : i < 4)
    (start : u.rip = plus p.entry 38) {v : Word} (answer : u.regs.rax = v) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .linuxX86 p i 38 4 (.slot .write 8 8)] t ∧
    Active .linux p s n i k t ∧ Local .linux p i u.mem t.mem ∧
    t.rip = plus p.entry 42 ∧ t.mem.readSize .q (output p i) = v := by
  have g := e.geometry
  have broad := h.broad
  have address : u.regs.rbx+8 = output p i := by
    rw [h.cursor];exact outEq p i
  have room : inside p.context (output p i) 8 := outRoom g small
  have room' : inside (p.report (profile .linux) i) (output p i) 8 := by
    simp only [inside,Key.report,outEq,profile,platform,if_true,if_false,reduceCtorEq]
    skip
    omega
  let t1 := op48894308 u
  have pc0 : u.rip = plus p.entry 38 := start
  have ev0 : observe u ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ = ⟨plus p.entry 38,4,Operand.data .linuxX86 p i (.slot .write 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    change u.regs.rbx+8 = plus p.ctx (16+40*i+8)
    rw [h.cursor];simp [Key.slot,plus,BitVec.add_assoc,BitVec.ofNat_add]
  have written : t1.mem = u.mem.writeSize .q (output p i) v := by
    change u.mem.writeSize .q (u.regs.rbx+8) (u.regs.rax) = _
    rw [address,answer]
  have mem : MemoryFrame (fun x => ∃ j < 8, x = output p i+BitVec.ofNat 64 j) u.mem t1.mem := by
    rw [written];exact MemoryFrame.word _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
  obtain ⟨active,localMem⟩ := Active.store (t := t1) g h hi small room room' mem h.live
    rfl rfl rfl rfl rfl rfl
  have following : t1.rip = plus p.entry 42 := by
    change u.rip+4 = _
    rw [start];simp [plus,BitVec.add_assoc]
  refine ⟨t1,?_,active,localMem,following,?_⟩
  rotate_left
  · rw [written];exact Quic.DerIntGet.X86_64.readWordWrite _ _ _
  refine congrStep (bodyStep (t := u) e broad 38 4 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .rbx, disp := 8}) (.reg .rax), 4⟩ (by rfl) pc0 h.live ?_) ev0
  rw [op48894308_eq u h.live]
  exact .nil _

theorem store_macos {l : Load .macosX86} (e : Loaded .macos l p s)
    (h : Active .macos p s n i k u)
    (hi : i < n) (small : i < 4)
    (start : u.rip = plus p.entry 36) {v : Word} (answer : u.regs.rax = v) :
    ∃ t, Segment (engine .macos p) p.ret u [cpu .macosX86 p i 36 3 (.slot .write 8 4)] t ∧
    Active .macos p s n i k t ∧ Local .macos p i u.mem t.mem ∧
    t.rip = plus p.entry 39 ∧ half t.mem (output p i) = v.setWidth 32 := by
  have g := e.geometry
  have broad := h.broad
  have address : u.regs.rbx+8 = output p i := by
    rw [h.cursor];exact outEq p i
  have room : inside p.context (output p i) 4 := by
    obtain ⟨a,b⟩ := outRoom g small
    exact ⟨a,by omega⟩
  have room' : inside (p.report (profile .macos) i) (output p i) 4 := by
    simp only [inside,Key.report,outEq,profile,platform,if_true,if_false,reduceCtorEq]
    skip
    omega
  let t1 := op894308 u
  have pc0 : u.rip = plus p.entry 36 := start
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rbx, disp := 8}) (.reg .rax), 3⟩ = ⟨plus p.entry 36,3,Operand.data .macosX86 p i (.slot .write 8 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    change u.regs.rbx+8 = plus p.ctx (16+40*i+8)
    rw [h.cursor];simp [Key.slot,plus,BitVec.add_assoc,BitVec.ofNat_add]
  have written : t1.mem = u.mem.writeSize .d (output p i) (Value.trunc .d v) := by
    change u.mem.writeSize .d (u.regs.rbx+8) (Value.trunc .d (u.regs.rax)) = _
    rw [address,answer]
  have mem : MemoryFrame (fun x => ∃ j < 4, x = output p i+BitVec.ofNat 64 j) u.mem t1.mem := by
    rw [written];exact halfFrame _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
  obtain ⟨active,localMem⟩ := Active.store (t := t1) g h hi small room room' mem h.live
    rfl rfl rfl rfl rfl rfl
  have following : t1.rip = plus p.entry 39 := by
    change u.rip+3 = _
    rw [start];simp [plus,BitVec.add_assoc]
  refine ⟨t1,?_,active,localMem,following,?_⟩
  rotate_left
  · rw [written,halfWrite]
    simp [lowResult,BitVec.zeroExtend]
  refine congrStep (bodyStep (t := u) e broad 36 3 (by decide) (by decide) (by decide)
    ⟨.mov .d (.mem {base := some .rbx, disp := 8}) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
  rw [op894308_eq u h.live]
  exact .nil _

theorem store_windows {l : Load .windowsX86} (e : Loaded .windows l p s)
    (h : Active .windows p s n i k u)
    (hi : i < n) (small : i < 4)
    (start : u.rip = plus p.entry 36) {v : Word} (answer : u.regs.rax = v) :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .windowsX86 p i 36 3 (.slot .write 8 4)] t ∧
    Active .windows p s n i k t ∧ Local .windows p i u.mem t.mem ∧
    t.rip = plus p.entry 39 ∧ half t.mem (output p i) = v.setWidth 32 := by
  have g := e.geometry
  have broad := h.broad
  have address : u.regs.rbx+8 = output p i := by
    rw [h.cursor];exact outEq p i
  have room : inside p.context (output p i) 4 := by
    obtain ⟨a,b⟩ := outRoom g small
    exact ⟨a,by omega⟩
  have room' : inside (p.report (profile .windows) i) (output p i) 4 := by
    simp only [inside,Key.report,outEq,profile,platform,if_true,if_false,reduceCtorEq]
    skip
    omega
  let t1 := op894308 u
  have pc0 : u.rip = plus p.entry 36 := start
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rbx, disp := 8}) (.reg .rax), 3⟩ = ⟨plus p.entry 36,3,Operand.data .windowsX86 p i (.slot .write 8 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    change u.regs.rbx+8 = plus p.ctx (16+40*i+8)
    rw [h.cursor];simp [Key.slot,plus,BitVec.add_assoc,BitVec.ofNat_add]
  have written : t1.mem = u.mem.writeSize .d (output p i) (Value.trunc .d v) := by
    change u.mem.writeSize .d (u.regs.rbx+8) (Value.trunc .d (u.regs.rax)) = _
    rw [address,answer]
  have mem : MemoryFrame (fun x => ∃ j < 4, x = output p i+BitVec.ofNat 64 j) u.mem t1.mem := by
    rw [written];exact halfFrame _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
  obtain ⟨active,localMem⟩ := Active.store (t := t1) g h hi small room room' mem h.live
    rfl rfl rfl rfl rfl rfl
  have following : t1.rip = plus p.entry 39 := by
    change u.rip+3 = _
    rw [start];simp [plus,BitVec.add_assoc]
  refine ⟨t1,?_,active,localMem,following,?_⟩
  rotate_left
  · rw [written,halfWrite]
    simp [lowResult,BitVec.zeroExtend]
  refine congrStep (bodyStep (t := u) e broad 36 3 (by decide) (by decide) (by decide)
    ⟨.mov .d (.mem {base := some .rbx, disp := 8}) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
  rw [op894308_eq u h.live]
  exact .nil _

theorem store_windows_cleanup {l : Load .windowsX86} (e : Loaded .windows l p s)
    (h : Active .windows p s n i k u)
    (hi : i < n) (small : i < 4)
    (start : u.rip = plus p.entry 44) {v : Word} (answer : u.regs.rax = v) :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .windowsX86 p i 44 3 (.slot .write 12 4)] t ∧
    Active .windows p s n i k t ∧ Local .windows p i u.mem t.mem ∧
    t.rip = plus p.entry 47 ∧ half t.mem (output p i+4) = v.setWidth 32 ∧
    half t.mem (output p i) = half u.mem (output p i) := by
  have g := e.geometry
  have broad := h.broad
  have address : u.regs.rbx+12 = output p i+4 := by
    rw [h.cursor];exact outHigh p i
  have room : inside p.context (output p i+4) 4 := upperRoom g small
  have room' : inside (p.report (profile .windows) i) (output p i+4) 4 := by
    simp only [inside,Key.report,outEq,profile,platform,if_true,if_false,reduceCtorEq]
    rw [upperNat g small]
    omega
  let t1 := op89430c u
  have pc0 : u.rip = plus p.entry 44 := start
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rbx, disp := 12}) (.reg .rax), 3⟩ = ⟨plus p.entry 44,3,Operand.data .windowsX86 p i (.slot .write 12 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    change u.regs.rbx+12 = plus p.ctx (16+40*i+12)
    rw [h.cursor];simp [Key.slot,plus,BitVec.add_assoc,BitVec.ofNat_add]
  have written : t1.mem = u.mem.writeSize .d (output p i+4) (Value.trunc .d v) := by
    change u.mem.writeSize .d (u.regs.rbx+12) (Value.trunc .d (u.regs.rax)) = _
    rw [address,answer]
  have mem : MemoryFrame (fun x => ∃ j < 4, x = output p i+4+BitVec.ofNat 64 j) u.mem t1.mem := by
    rw [written];exact halfFrame _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
  obtain ⟨active,localMem⟩ := Active.store (t := t1) g h hi small room room' mem h.live
    rfl rfl rfl rfl rfl rfl
  have following : t1.rip = plus p.entry 47 := by
    change u.rip+3 = _
    rw [start];simp [plus,BitVec.add_assoc]
  refine ⟨t1,?_,active,localMem,following,?_⟩
  rotate_left
  · refine ⟨?_,preserveLow _ mem⟩
    rw [written,halfWrite]
    simp [lowResult,BitVec.zeroExtend]
  refine congrStep (bodyStep (t := u) e broad 44 3 (by decide) (by decide) (by decide)
    ⟨.mov .d (.mem {base := some .rbx, disp := 12}) (.reg .rax), 3⟩ (by rfl) pc0 h.live ?_) ev0
  rw [op89430c_eq u h.live]
  exact .nil _


end Quic.ShellClose.X86_64
