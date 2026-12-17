import Proofs.QuicShellClockX86Flags

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model destination Reply area)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem areaKeeps (g : Geometry .clock (profile os) p) (f : MemoryFrame (area os p) m z) :
    z.readSize .q p.arg = m.readSize .q p.arg ∧ z.readSize .q (p.arg+8) = m.readSize .q (p.arg+8) := by
  refine ⟨MemoryFrame.read64 f _ ?_,MemoryFrame.read64 f _ ?_⟩
  · intro i hi h
    exact g.apart _ (Clock.inBuffer g (i := i) (by omega)) h.2.1
  · intro i hi h
    have room : inside (p.buffer .clock) (p.arg+8) 8 :=
      inside_offset g.buffer (d := 8) (w := 8) (by change _ ≤ 48;decide) (by decide)
    exact g.apart _ (offset_in g.buffer room hi) h.2.1

theorem request_macos_0 {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (h : Stable .macos p s u) (initPC : u.rip = plus p.entry 17) (arg : u.regs.rbx = p.arg) :
    ∃ v t, Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 17 5 .none,cpu .clock .macosX86 p 22 5 .pushReturn,bridge p ⟨0x10001ea96,[0xff,0x25,0xcc,0x75,0x00,0x00],0x100026068⟩ 0 6 true] t ∧
      TransferOK .macos p s v t .first .monotonic ∧
      destination .macos t .first = Region.mk 0 0 ∧ v.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 17 := initPC
  have ev0 : observe u ⟨.mov .d (.reg .rdi) (.imm 6), 5⟩ = ⟨plus p.entry 17,5,[]⟩ := by simp only [observe,pc0]
  let t1 := opbf06000000 u
  have next0 : t1.rip = plus p.entry 22 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pre : Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 17 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 17 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.imm 6), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opbf06000000_eq u h.live]
    exact .nil _
  have active : Active .macos p s t1 :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,arg,fun _ => trivial⟩
  have dst : destination .macos t1 .first = Region.mk 0 0 := rfl
  have allowed : Permitted .macos p t1 .first := by
    exact ⟨by change (0#64).toNat+0 ≤ 2^64;decide,fun v hv => False.elim (Nat.not_lt_zero _ hv.2)⟩
  obtain ⟨t,call,ready⟩ := transfer_macos_0 e active next0 .monotonic rfl ⟨rfl,rfl⟩ allowed
  exact ⟨t1,t,pre.append call,ready,ready.dst.trans dst,rfl⟩

theorem request_macos_1 {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (initPC : u.rip = plus p.entry 45)  :
    ∃ v t, Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 45 5 .none,cpu .clock .macosX86 p 50 5 .pushReturn,bridge p ⟨0x10001ea96,[0xff,0x25,0xcc,0x75,0x00,0x00],0x100026068⟩ 0 6 true] t ∧
      TransferOK .macos p s v t .first .wall ∧
      destination .macos t .first = Region.mk 0 0 ∧ v.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 45 := initPC
  have ev0 : observe u ⟨.mov .d (.reg .rdi) (.imm 0), 5⟩ = ⟨plus p.entry 45,5,[]⟩ := by simp only [observe,pc0]
  let t1 := opbf00000000 u
  have next0 : t1.rip = plus p.entry 50 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pre : Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 45 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 45 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.imm 0), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [opbf00000000_eq u h.live]
    exact .nil _
  have active : Active .macos p s t1 :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩
  have dst : destination .macos t1 .first = Region.mk 0 0 := rfl
  have allowed : Permitted .macos p t1 .first := by
    exact ⟨by change (0#64).toNat+0 ≤ 2^64;decide,fun v hv => False.elim (Nat.not_lt_zero _ hv.2)⟩
  obtain ⟨t,call,ready⟩ := transfer_macos_1 e active next0 .wall rfl ⟨rfl,rfl⟩ allowed
  exact ⟨t1,t,pre.append call,ready,ready.dst.trans dst,rfl⟩

theorem request_macos_2 {l : Load .macosX86} (e : Loaded .clock .macos l p s)
    (h : Active .macos p s u) (initPC : u.rip = plus p.entry 74)  :
    ∃ v t, Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 74 4 .none,cpu .clock .macosX86 p 78 5 .none,cpu .clock .macosX86 p 83 5 .pushReturn,bridge p ⟨0x10001ea90,[0xff,0x25,0xca,0x75,0x00,0x00],0x100026060⟩ 0 6 true] t ∧
      TransferOK .macos p s v t .second (.entropy 0 32) ∧
      destination .macos t .second = Clock.remaining p 0 32 ∧ v.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 74 := initPC
  have ev0 : observe u ⟨.lea .q .rdi {base := some .rbx, disp := 16}, 4⟩ = ⟨plus p.entry 74,4,[]⟩ := by simp only [observe,pc0]
  let t1 := op488d7b10 u
  have next0 : t1.rip = plus p.entry 78 := by
    change u.rip+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 78 := next0
  have ev1 : observe t1 ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩ = ⟨plus p.entry 78,5,[]⟩ := by simp only [observe,pc1]
  let t2 := opbe20000000 t1
  have next1 : t2.rip = plus p.entry 83 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have pre : Segment (engine .macos p) p.ret u [cpu .clock .macosX86 p 74 4 .none,cpu .clock .macosX86 p 78 5 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 74 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rbx, disp := 16}, 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488d7b10_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 78 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opbe20000000_eq t1 h.live]
    exact .nil _
  have active : Active .macos p s t2 :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩
  have ptr : t2.regs.rdi = p.arg+16 := congrArg (fun x : Word => x+16) h.arg
  have room := Clock.room g (i := 0) (n := 32) (by decide) (by decide)
  have dst : destination .macos t2 .second = Clock.remaining p 0 32 := by
    change Region.mk (t2.regs.rdi) 32 = _
    rw [ptr];rfl
  have allowed : Permitted .macos p t2 .second := by
    unfold Permitted
    rw [dst]
    exact ⟨room.1,fun v hv => e.canonicalData v (.inr (.inr (.inr (room.2 v hv))))⟩
  obtain ⟨t,call,ready⟩ := transfer_macos_2 e active next1 (.entropy 0 32) rfl ⟨rfl,by decide,rfl,rfl,ptr,rfl⟩ allowed
  exact ⟨t2,t,pre.append call,ready,ready.dst.trans dst,rfl⟩

def winSlot (p : Key) : Region := ⟨Clock.scratch .windowsX86 p,8⟩

theorem winRoom (g : Geometry .clock .windowsX86 p) :
    inside (p.stack .clock .windowsX86) (Clock.scratch .windowsX86 p) 8 ∧
    (winSlot p).Valid ∧ ∀ x, (winSlot p).Contains x → transient .windows p x := by
  have room := g.room 32 8 (by decide) (by decide)
  let frame := p.frame .clock .windowsX86
  have low := g.low
  have top := g.frame_nat
  change 88 + _ + _ ≤ p.sp.toNat at low
  change frame.toNat = p.sp.toNat - 88 at top
  have valid : (Region.mk frame 88).Valid := by
    change frame.toNat + 88 ≤ 2^64;omega
  have nat : (Clock.scratch .windowsX86 p).toNat = frame.toNat + 32 :=
    offset_nat valid (d := 32) (w := 8) (by change 32+8 ≤ 88;decide) (by decide)
  refine ⟨room,?_,?_⟩
  · change (Clock.scratch .windowsX86 p).toNat + 8 ≤ 2^64;omega
  · intro x hx
    refine .inl ⟨⟨Nat.le_trans room.1 hx.1,Nat.lt_of_lt_of_le hx.2 room.2⟩,?_⟩
    change (Clock.scratch .windowsX86 p).toNat ≤ x.toNat ∧ x.toNat < (Clock.scratch .windowsX86 p).toNat+8 at hx
    change x.toNat < frame.toNat+40
    omega

theorem request_windows_1 {l : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (initPC : u.rip = plus p.entry 25)  :
    ∃ v t, Segment (engine .windows p) p.ret u [cpu .clock .windowsX86 p 25 5 .none,cpu .clock .windowsX86 p 30 5 .pushReturn,bridge p ⟨0x1400206d0,[0xff,0x25,0x72,0x14,0x00,0x00],0x140021b48⟩ 0 6 true] t ∧
      TransferOK .windows p s v t .first .wall ∧
      destination .windows t .first = winSlot p ∧ v.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 25 := initPC
  have ev0 : observe u ⟨.lea .q .rcx {base := some .rsp, disp := 32}, 5⟩ = ⟨plus p.entry 25,5,[]⟩ := by simp only [observe,pc0]
  let t1 := op488d4c2420 u
  have next0 : t1.rip = plus p.entry 30 := by
    change u.rip+5 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pre : Segment (engine .windows p) p.ret u [cpu .clock .windowsX86 p 25 5 .none] t1 := by
    refine congrStep (bodyStep (t := u) e h.broad 25 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rcx {base := some .rsp, disp := 32}, 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488d4c2420_eq u h.live]
    exact .nil _
  have active : Active .windows p s t1 :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩
  have ptr : t1.regs.rcx = Clock.scratch .windowsX86 p := by
    change u.regs.rsp+32 = _
    rw [h.sp];rfl
  obtain ⟨room,valid,_⟩ := winRoom g
  have dst : destination .windows t1 .first = winSlot p := by
    change Region.mk (t1.regs.rcx) 8 = _
    rw [ptr];rfl
  have allowed : Permitted .windows p t1 .first := by
    unfold Permitted
    rw [dst]
    exact ⟨valid,fun v hv => e.canonicalData v (.inl ⟨Nat.le_trans room.1 hv.1,Nat.lt_of_lt_of_le hv.2 room.2⟩)⟩
  obtain ⟨t,call,ready⟩ := transfer_windows_1 e active next0 .wall rfl ⟨rfl,rfl,ptr⟩ allowed
  exact ⟨t1,t,pre.append call,ready,ready.dst.trans dst,rfl⟩

theorem request_windows_2 {l : Load .windowsX86} (e : Loaded .clock .windows l p s)
    (h : Active .windows p s u) (initPC : u.rip = plus p.entry 67)  :
    ∃ v t, Segment (engine .windows p) p.ret u [cpu .clock .windowsX86 p 67 2 .none,cpu .clock .windowsX86 p 69 4 .none,cpu .clock .windowsX86 p 73 6 .none,cpu .clock .windowsX86 p 79 6 .none,cpu .clock .windowsX86 p 85 5 .pushReturn,bridge p ⟨0x1400206e0,[0xff,0x25,0x0a,0x15,0x00,0x00],0x140021bf0⟩ 0 6 true] t ∧
      TransferOK .windows p s v t .second (.entropy 0 32) ∧
      destination .windows t .second = Clock.remaining p 0 32 ∧ v.mem = u.mem := by
  have g := e.geometry
  have pc0 : u.rip = plus p.entry 67 := initPC
  have ev0 : observe u ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ = ⟨plus p.entry 67,2,[]⟩ := by simp only [observe,pc0]
  let t1 := op31c9 u
  have next0 : t1.rip = plus p.entry 69 := by
    change u.rip+2 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 69 := next0
  have ev1 : observe t1 ⟨.lea .q .rdx {base := some .rbx, disp := 16}, 4⟩ = ⟨plus p.entry 69,4,[]⟩ := by simp only [observe,pc1]
  let t2 := op488d5310 t1
  have next1 : t2.rip = plus p.entry 73 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have pc2 : t2.rip = plus p.entry 73 := next1
  have ev2 : observe t2 ⟨.mov .d (.reg .r8) (.imm 32), 6⟩ = ⟨plus p.entry 73,6,[]⟩ := by simp only [observe,pc2]
  let t3 := op41b820000000 t2
  have next2 : t3.rip = plus p.entry 79 := by
    change t2.rip+6 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have pc3 : t3.rip = plus p.entry 79 := next2
  have ev3 : observe t3 ⟨.mov .d (.reg .r9) (.imm 2), 6⟩ = ⟨plus p.entry 79,6,[]⟩ := by simp only [observe,pc3]
  let t4 := op41b902000000 t3
  have next3 : t4.rip = plus p.entry 85 := by
    change t3.rip+6 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have pre : Segment (engine .windows p) p.ret u [cpu .clock .windowsX86 p 67 2 .none,cpu .clock .windowsX86 p 69 4 .none,cpu .clock .windowsX86 p 73 6 .none,cpu .clock .windowsX86 p 79 6 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 67 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op31c9_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 69 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .rbx, disp := 16}, 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d5310_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 73 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 32), 6⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op41b820000000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 79 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r9) (.imm 2), 6⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op41b902000000_eq t3 h.live]
    exact .nil _
  have active : Active .windows p s t4 :=
    ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.error⟩
  have ptr : t4.regs.rdx = p.arg+16 := congrArg (fun x : Word => x+16) h.arg
  have room := Clock.room g (i := 0) (n := 32) (by decide) (by decide)
  have dst : destination .windows t4 .second = Clock.remaining p 0 32 := by
    change Region.mk (t4.regs.rdx) 32 = _
    rw [ptr];rfl
  have allowed : Permitted .windows p t4 .second := by
    unfold Permitted
    rw [dst]
    exact ⟨room.1,fun v hv => e.canonicalData v (.inr (.inr (.inr (room.2 v hv))))⟩
  obtain ⟨t,call,ready⟩ := transfer_windows_2 e active next3 (.entropy 0 32) rfl ⟨rfl,by decide,rfl,rfl,rfl,ptr,rfl,rfl⟩ allowed
  exact ⟨t4,t,pre.append call,ready,ready.dst.trans dst,rfl⟩

end Quic.ShellTime.X86_64
