import Proofs.QuicShellClockARM64Flags

namespace Quic.ShellTime.ARM64
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open ClockProof (engine model destination Reply area)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem areaKeeps (g : Geometry .clock (profile os) p) (f : MemoryFrame (area os p) m z) :
    z.read64 p.arg = m.read64 p.arg ∧ z.read64 (p.arg+8) = m.read64 (p.arg+8) := by
  refine ⟨MemoryFrame.read64 f _ ?_,MemoryFrame.read64 f _ ?_⟩
  · intro i hi h
    exact g.apart _ (Clock.inBuffer g (i := i) (by omega)) h.2.1
  · intro i hi h
    have room : inside (p.buffer .clock) (p.arg+8) 8 :=
      inside_offset g.buffer (d := 8) (w := 8) (by change _ ≤ 48;decide) (by decide)
    exact g.apart _ (offset_in g.buffer room hi) h.2.1

theorem request_macos_0 {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (h : Stable .macos p s u) (initPC : u.pc = plus p.entry 32) (arg : reg u 19 = p.arg) :
    ∃ v t, Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 32 4 .none,cpu .clock .macosArm p 36 4 .none,cpu .clock .macosArm p 40 4 .none,bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 0 4 false,bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 4 4 true,bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 8 4 false] t ∧
      TransferOK .macos p s v t .first .monotonic ∧
      destination .macos t .first = Region.mk 0 0 ∧ v.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 32 := initPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 20) 9 0) = ⟨plus p.entry 32,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opd2800134 u
  have next0 : t1.pc = plus p.entry 36 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 36 := next0
  have ev1 : observe t1 (.moveWide .W32 .MOVZ (.gpr 0) 6 0) = ⟨plus p.entry 36,4,[]⟩ := by simp only [observe,pc1]
  let t2 := op528000c0 t1
  have next1 : t2.pc = plus p.entry 40 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have pre : Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 32 4 .none,cpu .clock .macosArm p 36 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨8,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 20) 9 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800134_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨9,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 0) 6 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op528000c0_eq _ t1]
    exact .nil _
  have active : Active .macos p s t2 :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,arg,fun _ => rfl⟩
  have dst : destination .macos t2 .first = Region.mk 0 0 := rfl
  have allowed : Permitted .macos p t2 .first := by
    exact fun no => False.elim (no rfl)
  obtain ⟨t,call,ready⟩ := transfer_macos_0 e active next1 .monotonic rfl ⟨rfl,rfl⟩ allowed
  exact ⟨t2,t,pre.append call,ready,ready.dst.trans dst,rfl⟩

theorem request_macos_1 {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (initPC : u.pc = plus p.entry 60)  :
    ∃ v t, Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 60 4 .none,cpu .clock .macosArm p 64 4 .none,bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 0 4 false,bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 4 4 true,bridge p ⟨0x10001c58c,[0x70,0x00,0x00,0x90,0x10,0x36,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028068⟩ 8 4 false] t ∧
      TransferOK .macos p s v t .first .wall ∧
      destination .macos t .first = Region.mk 0 0 ∧ v.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 60 := initPC
  have ev0 : observe u (.moveWide .W32 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 60,4,[]⟩ := by simp only [observe,pc0]
  let t1 := op52800000 u
  have next0 : t1.pc = plus p.entry 64 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pre : Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 60 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨15,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op52800000_eq _ u]
    exact .nil _
  have active : Active .macos p s t1 :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩
  have dst : destination .macos t1 .first = Region.mk 0 0 := rfl
  have allowed : Permitted .macos p t1 .first := by
    exact fun no => False.elim (no rfl)
  obtain ⟨t,call,ready⟩ := transfer_macos_1 e active next0 .wall rfl ⟨rfl,rfl⟩ allowed
  exact ⟨t1,t,pre.append call,ready,ready.dst.trans dst,rfl⟩

theorem request_macos_2 {l : Load .macosArm} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (initPC : u.pc = plus p.entry 88)  :
    ∃ v t, Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 88 4 .none,cpu .clock .macosArm p 92 4 .none,cpu .clock .macosArm p 96 4 .none,bridge p ⟨0x10001c580,[0x70,0x00,0x00,0x90,0x10,0x32,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028060⟩ 0 4 false,bridge p ⟨0x10001c580,[0x70,0x00,0x00,0x90,0x10,0x32,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028060⟩ 4 4 true,bridge p ⟨0x10001c580,[0x70,0x00,0x00,0x90,0x10,0x32,0x40,0xf9,0x00,0x02,0x1f,0xd6],0x100028060⟩ 8 4 false] t ∧
      TransferOK .macos p s v t .second (.entropy 0 32) ∧
      destination .macos t .second = Clock.remaining p 0 32 ∧ v.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 88 := initPC
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 16 false) = ⟨plus p.entry 88,4,[]⟩ := by simp only [observe,pc0]
  let t1 := op91004260 u
  have next0 : t1.pc = plus p.entry 92 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 92 := next0
  have ev1 : observe t1 (.moveWide .W64 .MOVZ (.gpr 1) 32 0) = ⟨plus p.entry 92,4,[]⟩ := by simp only [observe,pc1]
  let t2 := opd2800401 t1
  have next1 : t2.pc = plus p.entry 96 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have pre : Segment (engine .macos p) p.ret u [cpu .clock .macosArm p 88 4 .none,cpu .clock .macosArm p 92 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨22,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 16 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op91004260_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨23,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 1) 32 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [opd2800401_eq _ t1]
    exact .nil _
  have active : Active .macos p s t2 :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩
  have ptr : reg t2 0 = p.arg+16 := congrArg (fun x : Word => x+16) h.arg
  have room := Clock.room g (i := 0) (n := 32) (by decide) (by decide)
  have dst : destination .macos t2 .second = Clock.remaining p 0 32 := by
    change Region.mk (reg t2 0) 32 = _
    rw [ptr];rfl
  have allowed : Permitted .macos p t2 .second := by
    unfold Permitted
    rw [dst]
    refine fun _ => ⟨room.1,(MemoryFrame.writeable active.broad _ _).trans (e.contextWrite rfl _ _ ?_)⟩
    exact inside_offset g.buffer (d := 16) (w := 32) (by change _ ≤ 48;decide) (by decide)
  obtain ⟨t,call,ready⟩ := transfer_macos_2 e active next1 (.entropy 0 32) rfl ⟨rfl,by decide,rfl,rfl,ptr,rfl⟩ allowed
  exact ⟨t2,t,pre.append call,ready,ready.dst.trans dst,rfl⟩

def winSlot (p : Key) : Region := ⟨Clock.scratch .windowsArm p,8⟩

theorem winRoom (g : Geometry .clock .windowsArm p) :
    inside (p.stack .clock .windowsArm) (Clock.scratch .windowsArm p) 8 ∧
    (winSlot p).Valid ∧ ∀ x, (winSlot p).Contains x → transient .windows p x := by
  have room := g.room 96 8 (by decide) (by decide)
  let frame := p.frame .clock .windowsArm
  have low := g.low
  have top := g.frame_nat
  change 112 + _ + _ ≤ p.sp.toNat at low
  change frame.toNat = p.sp.toNat - 112 at top
  have valid : (Region.mk frame 112).Valid := by
    change frame.toNat + 112 ≤ 2^64;omega
  have nat : (Clock.scratch .windowsArm p).toNat = frame.toNat + 96 :=
    offset_nat valid (d := 96) (w := 8) (by change 96+8 ≤ 112;decide) (by decide)
  refine ⟨room,?_,?_⟩
  · change (Clock.scratch .windowsArm p).toNat + 8 ≤ 2^64;omega
  · intro x hx
    refine .inl ⟨⟨Nat.le_trans room.1 hx.1,Nat.lt_of_lt_of_le hx.2 room.2⟩,?_⟩
    change (Clock.scratch .windowsArm p).toNat ≤ x.toNat ∧ x.toNat < (Clock.scratch .windowsArm p).toNat+8 at hx
    right;change frame.toNat+96 ≤ x.toNat
    omega

theorem request_windows_1 {l : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (initPC : u.pc = plus p.entry 44)  :
    ∃ v t, Segment (engine .windows p) p.ret u [cpu .clock .windowsArm p 44 4 .none,cpu .clock .windowsArm p 48 4 .none,bridge p ⟨0x14001dd58,[0x10,0x00,0x00,0xb0,0x10,0xda,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebb0⟩ 0 4 false,bridge p ⟨0x14001dd58,[0x10,0x00,0x00,0xb0,0x10,0xda,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebb0⟩ 4 4 true,bridge p ⟨0x14001dd58,[0x10,0x00,0x00,0xb0,0x10,0xda,0x45,0xf9,0x00,0x02,0x1f,0xd6],0x14001ebb0⟩ 8 4 false] t ∧
      TransferOK .windows p s v t .first .wall ∧
      destination .windows t .first = winSlot p ∧ v.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 44 := initPC
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) = ⟨plus p.entry 44,4,[]⟩ := by simp only [observe,pc0]
  let t1 := op910183e0 u
  have next0 : t1.pc = plus p.entry 48 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pre : Segment (engine .windows p) p.ret u [cpu .clock .windowsArm p 44 4 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨11,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 0) .sp 96 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910183e0_eq _ u]
    exact .nil _
  have active : Active .windows p s t1 :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩
  have ptr : reg t1 0 = Clock.scratch .windowsArm p := by
    change u.sp+96 = _
    rw [h.sp];rfl
  obtain ⟨room,valid,_⟩ := winRoom g
  have dst : destination .windows t1 .first = winSlot p := by
    change Region.mk (reg t1 0) 8 = _
    rw [ptr];rfl
  have allowed : Permitted .windows p t1 .first := by
    unfold Permitted
    rw [dst]
    exact fun _ => ⟨valid,(MemoryFrame.writeable active.broad _ _).trans (e.stackWrite _ _ room)⟩
  obtain ⟨t,call,ready⟩ := transfer_windows_1 e active next0 .wall rfl ⟨rfl,rfl,ptr⟩ allowed
  exact ⟨t1,t,pre.append call,ready,ready.dst.trans dst,rfl⟩

theorem request_windows_2 {l : Load .windowsArm} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (initPC : u.pc = plus p.entry 92)  :
    ∃ v t, Segment (engine .windows p) p.ret u [cpu .clock .windowsArm p 92 4 .none,cpu .clock .windowsArm p 96 4 .none,cpu .clock .windowsArm p 100 4 .none,cpu .clock .windowsArm p 104 4 .none,cpu .clock .windowsArm p 108 4 .none,bridge p ⟨0x14001dd64,[0x10,0x00,0x00,0xb0,0x10,0x2e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec58⟩ 0 4 false,bridge p ⟨0x14001dd64,[0x10,0x00,0x00,0xb0,0x10,0x2e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec58⟩ 4 4 true,bridge p ⟨0x14001dd64,[0x10,0x00,0x00,0xb0,0x10,0x2e,0x46,0xf9,0x00,0x02,0x1f,0xd6],0x14001ec58⟩ 8 4 false] t ∧
      TransferOK .windows p s v t .second (.entropy 0 32) ∧
      destination .windows t .second = Clock.remaining p 0 32 ∧ v.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.pc = plus p.entry 92 := initPC
  have ev0 : observe u (.moveWide .W64 .MOVZ (.gpr 0) 0 0) = ⟨plus p.entry 92,4,[]⟩ := by simp only [observe,pc0]
  let t1 := opd2800000 u
  have next0 : t1.pc = plus p.entry 96 := by
    change u.pc+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.pc = plus p.entry 96 := next0
  have ev1 : observe t1 (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 16 false) = ⟨plus p.entry 96,4,[]⟩ := by simp only [observe,pc1]
  let t2 := op91004261 t1
  have next1 : t2.pc = plus p.entry 100 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have pc2 : t2.pc = plus p.entry 100 := next1
  have ev2 : observe t2 (.moveWide .W32 .MOVZ (.gpr 2) 32 0) = ⟨plus p.entry 100,4,[]⟩ := by simp only [observe,pc2]
  let t3 := op52800402 t2
  have next2 : t3.pc = plus p.entry 104 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have pc3 : t3.pc = plus p.entry 104 := next2
  have ev3 : observe t3 (.moveWide .W32 .MOVZ (.gpr 3) 2 0) = ⟨plus p.entry 104,4,[]⟩ := by simp only [observe,pc3]
  let t4 := op52800043 t3
  have next3 : t4.pc = plus p.entry 108 := by
    change t3.pc+4 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have pre : Segment (engine .windows p) p.ret u [cpu .clock .windowsArm p 92 4 .none,cpu .clock .windowsArm p 96 4 .none,cpu .clock .windowsArm p 100 4 .none,cpu .clock .windowsArm p 104 4 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨23,by decide⟩
      (.moveWide .W64 .MOVZ (.gpr 0) 0 0) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opd2800000_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨24,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 16 false) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op91004261_eq _ t1]
    refine congrStep (bodyStep (t := t2) e h.broad ⟨25,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 2) 32 0) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [op52800402_eq _ t2]
    refine congrStep (bodyStep (t := t3) e h.broad ⟨26,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 3) 2 0) (by rfl) pc3 h.live (by intro h;cases h) ?_) ev3
    rw [op52800043_eq _ t3]
    exact .nil _
  have active : Active .windows p s t4 :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.error⟩
  have ptr : reg t4 1 = p.arg+16 := congrArg (fun x : Word => x+16) h.arg
  have room := Clock.room g (i := 0) (n := 32) (by decide) (by decide)
  have dst : destination .windows t4 .second = Clock.remaining p 0 32 := by
    change Region.mk (reg t4 1) 32 = _
    rw [ptr];rfl
  have allowed : Permitted .windows p t4 .second := by
    unfold Permitted
    rw [dst]
    refine fun _ => ⟨room.1,(MemoryFrame.writeable active.broad _ _).trans (e.contextWrite rfl _ _ ?_)⟩
    exact inside_offset g.buffer (d := 16) (w := 32) (by change _ ≤ 48;decide) (by decide)
  obtain ⟨t,call,ready⟩ := transfer_windows_2 e active next3 (.entropy 0 32) rfl ⟨rfl,by decide,rfl,rfl,rfl,ptr,rfl,rfl⟩ allowed
  exact ⟨t4,t,pre.append call,ready,ready.dst.trans dst,rfl⟩

end Quic.ShellTime.ARM64
