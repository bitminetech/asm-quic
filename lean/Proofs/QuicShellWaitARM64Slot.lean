import Proofs.QuicShellWaitARM64Emit



namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem back_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    {us i : Nat} (h : Armed .linux p s w u) (loc : u.pc = plus p.entry 172)
    (time : Timed .linux p us u) (cnt : reg u 21 = BitVec.ofNat 64 w.sockets.length)
    (idx : reg u 22 = BitVec.ofNat 64 i) (rows : Prefix .linux p w (i+1) u.mem) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 172 4 .none,cpu .wait .linuxArm p 176 4 .none] t ∧
      Loop .linux p s w us (i+1) 132 t := by
  have g := e.geometry
  let t1 := op910006d6 u
  have pc0 : u.pc = plus p.entry 172 := loc
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false) = ⟨plus p.entry 172,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op17fffff5 t1
  have pc1 : t1.pc = plus p.entry 176 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.b (-44)) = ⟨plus p.entry 176,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have pos : t1.pc+(-44) = plus p.entry 132 := by
    rw [pc1]
    unfold plus
    bv_omega
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 172 4 .none,cpu .wait .linuxArm p 176 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨43,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910006d6_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨44,by decide⟩
      (.b (-44)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op17fffff5_eq _ t1]
    exact .nil _
  refine ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,pos,time,cnt,?_,rows⟩⟩
  change reg u 22+1 = _
  rw [idx,BitVec.ofNat_add];rfl

theorem slot_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) (us i : Nat) (u : State)
    (h : Loop .linux p s w us i 132 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.testPlan p .linuxArm ++ Wait.slotPlan p i .linuxArm) t ∧
      Loop .linux p s w us (i+1) 132 t := by
  obtain ⟨a,test,ha⟩ := loop_linux e input h lt
  obtain ⟨b,read,hb,x⟩ := load_linux e input ha lt
  obtain ⟨d,address,hd,y,ptr⟩ := address_linux e input hb lt x
  obtain ⟨v,stores,hv,loc,time,cnt,idx,rows⟩ := emit_linux e input hd lt y ptr
  obtain ⟨t,back,loop⟩ := back_linux e hv loc time cnt idx rows
  exact ⟨t,test.append (read.append (address.append (stores.append back))),loop⟩

theorem back_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    {us i : Nat} (h : Armed .macos p s w u) (loc : u.pc = plus p.entry 136)
    (time : Timed .macos p us u) (cnt : reg u 21 = BitVec.ofNat 64 w.sockets.length)
    (idx : reg u 22 = BitVec.ofNat 64 i) (rows : Prefix .macos p w (i+1) u.mem) :
    ∃ t, Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 136 4 .none,cpu .wait .macosArm p 140 4 .none] t ∧
      Loop .macos p s w us (i+1) 96 t := by
  have g := e.geometry
  let t1 := op910006d6 u
  have pc0 : u.pc = plus p.entry 136 := loc
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false) = ⟨plus p.entry 136,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op17fffff5 t1
  have pc1 : t1.pc = plus p.entry 140 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.b (-44)) = ⟨plus p.entry 140,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have pos : t1.pc+(-44) = plus p.entry 96 := by
    rw [pc1]
    unfold plus
    bv_omega
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 136 4 .none,cpu .wait .macosArm p 140 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨34,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910006d6_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨35,by decide⟩
      (.b (-44)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op17fffff5_eq _ t1]
    exact .nil _
  refine ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,pos,time,cnt,?_,rows⟩⟩
  change reg u 22+1 = _
  rw [idx,BitVec.ofNat_add];rfl

theorem slot_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) (us i : Nat) (u : State)
    (h : Loop .macos p s w us i 96 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.testPlan p .macosArm ++ Wait.slotPlan p i .macosArm) t ∧
      Loop .macos p s w us (i+1) 96 t := by
  obtain ⟨a,test,ha⟩ := loop_macos e input h lt
  obtain ⟨b,read,hb,x⟩ := load_macos e input ha lt
  obtain ⟨d,address,hd,y,ptr⟩ := address_macos e input hb lt x
  obtain ⟨v,stores,hv,loc,time,cnt,idx,rows⟩ := emit_macos e input hd lt y ptr
  obtain ⟨t,back,loop⟩ := back_macos e hv loc time cnt idx rows
  exact ⟨t,test.append (read.append (address.append (stores.append back))),loop⟩

theorem back_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    {us i : Nat} (h : Armed .windows p s w u) (loc : u.pc = plus p.entry 132)
    (time : Timed .windows p us u) (cnt : reg u 21 = BitVec.ofNat 64 w.sockets.length)
    (idx : reg u 22 = BitVec.ofNat 64 i) (rows : Prefix .windows p w (i+1) u.mem) :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 132 4 .none,cpu .wait .windowsArm p 136 4 .none] t ∧
      Loop .windows p s w us (i+1) 92 t := by
  have g := e.geometry
  let t1 := op910006d6 u
  have pc0 : u.pc = plus p.entry 132 := loc
  have ev0 : observe u (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false) = ⟨plus p.entry 132,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op17fffff5 t1
  have pc1 : t1.pc = plus p.entry 136 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.b (-44)) = ⟨plus p.entry 136,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have pos : t1.pc+(-44) = plus p.entry 92 := by
    rw [pc1]
    unfold plus
    bv_omega
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 132 4 .none,cpu .wait .windowsArm p 136 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨33,by decide⟩
      (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [op910006d6_eq _ u]
    refine congrStep (bodyStep (t := t1) e h.broad ⟨34,by decide⟩
      (.b (-44)) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op17fffff5_eq _ t1]
    exact .nil _
  refine ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,pos,time,cnt,?_,rows⟩⟩
  change reg u 22+1 = _
  rw [idx,BitVec.ofNat_add];rfl

theorem slot_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) (us i : Nat) (u : State)
    (h : Loop .windows p s w us i 92 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.testPlan p .windowsArm ++ Wait.slotPlan p i .windowsArm) t ∧
      Loop .windows p s w us (i+1) 92 t := by
  obtain ⟨a,test,ha⟩ := loop_windows e input h lt
  obtain ⟨b,read,hb,x⟩ := load_windows e input ha lt
  obtain ⟨d,address,hd,y,ptr⟩ := address_windows e input hb lt x
  obtain ⟨v,stores,hv,loc,time,cnt,idx,rows⟩ := emit_windows e input hd lt y ptr
  obtain ⟨t,back,loop⟩ := back_windows e hv loc time cnt idx rows
  exact ⟨t,test.append (read.append (address.append (stores.append back))),loop⟩

end Quic.ShellTime.ARM64.WaitProof
