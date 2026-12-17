import Proofs.QuicShellWaitX86Emit



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


theorem back_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    {us i : Nat} (h : Armed .linux p s w u) (loc : u.rip = plus p.entry 158)
    (time : Timed .linux p us u) (cnt : u.regs.r12 = BitVec.ofNat 64 w.sockets.length)
    (idx : u.regs.r13 = BitVec.ofNat 64 i) (rows : Prefix .linux p w (i+1) u.mem) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 158 3 .none,cpu .wait .linuxX86 p 161 2 .none] t ∧
      Loop .linux p s w us (i+1) 131 t := by
  have g := e.geometry
  let t1 := op49ffc5 u
  have pc0 : u.rip = plus p.entry 158 := loc
  have ev0 : observe u ⟨.un .inc .q (.reg .r13), 3⟩ = ⟨plus p.entry 158,3,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opebe0 t1
  have pc1 : t1.rip = plus p.entry 161 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.jmp (.rel (-32)), 2⟩ = ⟨plus p.entry 161,2,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have pos : t1.rip+2+(-32) = plus p.entry 131 := by
    rw [pc1]
    unfold plus
    bv_omega
  have ok : canonical (t1.rip+2+(-32)) = true := by
    rw [pos]
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 131) (w := 1)
      (by change _ ≤ (image .wait .linuxX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 158 3 .none,cpu .wait .linuxX86 p 161 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 158 3 (by decide) (by decide) (by decide)
      ⟨.un .inc .q (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op49ffc5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 161 2 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel (-32)), 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opebe0_eq t1 h.live ok]
    exact .nil _
  refine ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,pos,time,cnt,?_,rows⟩⟩
  change u.regs.r13+1 = _
  rw [idx,BitVec.ofNat_add];rfl

theorem slot_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) (us i : Nat) (u : Cpu)
    (h : Loop .linux p s w us i 131 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.testPlan p .linuxX86 ++ Wait.slotPlan p i .linuxX86) t ∧
      Loop .linux p s w us (i+1) 131 t := by
  obtain ⟨a,test,ha⟩ := loop_linux e input h lt
  obtain ⟨b,read,hb,x⟩ := load_linux e input ha lt
  obtain ⟨d,address,hd,y,ptr⟩ := address_linux e input hb lt x
  obtain ⟨v,stores,hv,loc,time,cnt,idx,rows⟩ := emit_linux e input hd lt y ptr
  obtain ⟨t,back,loop⟩ := back_linux e hv loc time cnt idx rows
  exact ⟨t,test.append (read.append (address.append (stores.append back))),loop⟩

theorem back_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    {us i : Nat} (h : Armed .macos p s w u) (loc : u.rip = plus p.entry 123)
    (time : Timed .macos p us u) (cnt : u.regs.r12 = BitVec.ofNat 64 w.sockets.length)
    (idx : u.regs.r13 = BitVec.ofNat 64 i) (rows : Prefix .macos p w (i+1) u.mem) :
    ∃ t, Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 123 3 .none,cpu .wait .macosX86 p 126 2 .none] t ∧
      Loop .macos p s w us (i+1) 96 t := by
  have g := e.geometry
  let t1 := op49ffc5 u
  have pc0 : u.rip = plus p.entry 123 := loc
  have ev0 : observe u ⟨.un .inc .q (.reg .r13), 3⟩ = ⟨plus p.entry 123,3,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opebe0 t1
  have pc1 : t1.rip = plus p.entry 126 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.jmp (.rel (-32)), 2⟩ = ⟨plus p.entry 126,2,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have pos : t1.rip+2+(-32) = plus p.entry 96 := by
    rw [pc1]
    unfold plus
    bv_omega
  have ok : canonical (t1.rip+2+(-32)) = true := by
    rw [pos]
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 96) (w := 1)
      (by change _ ≤ (image .wait .macosX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 123 3 .none,cpu .wait .macosX86 p 126 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 123 3 (by decide) (by decide) (by decide)
      ⟨.un .inc .q (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op49ffc5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 126 2 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel (-32)), 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opebe0_eq t1 h.live ok]
    exact .nil _
  refine ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,pos,time,cnt,?_,rows⟩⟩
  change u.regs.r13+1 = _
  rw [idx,BitVec.ofNat_add];rfl

theorem slot_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) (us i : Nat) (u : Cpu)
    (h : Loop .macos p s w us i 96 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.testPlan p .macosX86 ++ Wait.slotPlan p i .macosX86) t ∧
      Loop .macos p s w us (i+1) 96 t := by
  obtain ⟨a,test,ha⟩ := loop_macos e input h lt
  obtain ⟨b,read,hb,x⟩ := load_macos e input ha lt
  obtain ⟨d,address,hd,y,ptr⟩ := address_macos e input hb lt x
  obtain ⟨v,stores,hv,loc,time,cnt,idx,rows⟩ := emit_macos e input hd lt y ptr
  obtain ⟨t,back,loop⟩ := back_macos e hv loc time cnt idx rows
  exact ⟨t,test.append (read.append (address.append (stores.append back))),loop⟩

theorem back_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    {us i : Nat} (h : Armed .windows p s w u) (loc : u.rip = plus p.entry 117)
    (time : Timed .windows p us u) (cnt : u.regs.r12 = BitVec.ofNat 64 w.sockets.length)
    (idx : u.regs.r13 = BitVec.ofNat 64 i) (rows : Prefix .windows p w (i+1) u.mem) :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 117 3 .none,cpu .wait .windowsX86 p 120 2 .none] t ∧
      Loop .windows p s w us (i+1) 83 t := by
  have g := e.geometry
  let t1 := op49ffc5 u
  have pc0 : u.rip = plus p.entry 117 := loc
  have ev0 : observe u ⟨.un .inc .q (.reg .r13), 3⟩ = ⟨plus p.entry 117,3,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opebd9 t1
  have pc1 : t1.rip = plus p.entry 120 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.jmp (.rel (-39)), 2⟩ = ⟨plus p.entry 120,2,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have pos : t1.rip+2+(-39) = plus p.entry 83 := by
    rw [pc1]
    unfold plus
    bv_omega
  have ok : canonical (t1.rip+2+(-39)) = true := by
    rw [pos]
    apply e.canonicalCode
    have hit := offset_in g.code (inside_offset g.code (d := 83) (w := 1)
      (by change _ ≤ (image .wait .windowsX86).code.length; decide) (by decide))
      (show 0 < 1 by decide)
    exact .inl (by simpa [plus] using hit)
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 117 3 .none,cpu .wait .windowsX86 p 120 2 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 117 3 (by decide) (by decide) (by decide)
      ⟨.un .inc .q (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op49ffc5_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 120 2 (by decide) (by decide) (by decide)
      ⟨.jmp (.rel (-39)), 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opebd9_eq t1 h.live ok]
    exact .nil _
  refine ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,pos,time,cnt,?_,rows⟩⟩
  change u.regs.r13+1 = _
  rw [idx,BitVec.ofNat_add];rfl

theorem slot_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) (us i : Nat) (u : Cpu)
    (h : Loop .windows p s w us i 83 u) (lt : i < w.sockets.length) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.testPlan p .windowsX86 ++ Wait.slotPlan p i .windowsX86) t ∧
      Loop .windows p s w us (i+1) 83 t := by
  obtain ⟨a,test,ha⟩ := loop_windows e input h lt
  obtain ⟨b,read,hb,x⟩ := load_windows e input ha lt
  obtain ⟨d,address,hd,y,ptr⟩ := address_windows e input hb lt x
  obtain ⟨v,stores,hv,loc,time,cnt,idx,rows⟩ := emit_windows e input hd lt y ptr
  obtain ⟨t,back,loop⟩ := back_windows e hv loc time cnt idx rows
  exact ⟨t,test.append (read.append (address.append (stores.append back))),loop⟩

end Quic.ShellTime.X86_64.WaitProof
