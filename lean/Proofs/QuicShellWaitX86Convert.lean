import Proofs.QuicShellWaitX86Pair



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

open Quic.ShellWait (millis delay)

theorem convert_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (h : Armed .linux p s w u) (initPC : u.rip = plus p.entry 97)
    (us : Nat) (ok : us ≤ 60000000) (v : u.regs.rax = BitVec.ofNat 64 us)
    :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.convertPlan p .linuxX86) t ∧
      Armed .linux p s w t ∧ t.rip = plus p.entry 124 ∧ Timeout p us t.mem := by
  have g := e.geometry
  let t1 := op31d2 u
  have pc0 : u.rip = plus p.entry 97 := initPC
  have ev0 : observe u ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ = ⟨plus p.entry 97,2,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opb940420f00 t1
  have pc1 : t1.rip = plus p.entry 99 := by
    change u.rip+2 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rcx) (.imm 1000000), 5⟩ = ⟨plus p.entry 99,5,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op48f7f1 t2
  have pc2 : t2.rip = plus p.entry 104 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.muldiv .div .q (.reg .rcx), 3⟩ = ⟨plus p.entry 104,3,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op4889442420 t3
  have pc3 : t3.rip = plus p.entry 107 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ = ⟨plus p.entry 107,5,Operand.data .wait .linuxX86 p (.frame .write 32 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,show t3.regs.rsp = u.regs.rsp from rfl,h.sp,profile]
  let t5 := op4869d2e8030000 t4
  have pc4 : t4.rip = plus p.entry 112 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.imulr .q .rdx (.reg .rdx) (some 1000), 7⟩ = ⟨plus p.entry 112,7,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op4889542428 t5
  have pc5 : t5.rip = plus p.entry 119 := by
    change t4.rip+7 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ = ⟨plus p.entry 119,5,Operand.data .wait .linuxX86 p (.frame .write 40 8)⟩ := by
    simp [observe,pc5,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,show t5.regs.rsp = u.regs.rsp from rfl,h.sp,profile]
  have loc : t6.rip = plus p.entry 124 := by
    change t5.rip+5 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have first : MemoryFrame (transient .linux p) u.mem t4.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp+32) t3.regs.rax)
    rw [h.sp]
    exact MemoryFrame.word _ _ _ (fun j hj => tempAt (os := .linux) g (i := 32) (n := 8)
      (by decide) (by decide) hj)
  have wide := MemoryFrame.trans h.broad (transientFrame first)
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 97 2 .none,cpu .wait .linuxX86 p 99 5 .none,cpu .wait .linuxX86 p 104 3 .none,cpu .wait .linuxX86 p 107 5 (.frame .write 32 8),cpu .wait .linuxX86 p 112 7 .none,cpu .wait .linuxX86 p 119 5 (.frame .write 40 8)] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad 97 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op31d2_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 99 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rcx) (.imm 1000000), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opb940420f00_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 104 3 (by decide) (by decide) (by decide)
      ⟨.muldiv .div .q (.reg .rcx), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48f7f1_eq t2 h.live ⟨_,divideLow _ 1000000 (by decide)⟩]
    refine congrStep (bodyStep (t := t3) e h.broad 107 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4889442420_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e wide 112 7 (by decide) (by decide) (by decide)
      ⟨.imulr .q .rdx (.reg .rdx) (some 1000), 7⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op4869d2e8030000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e wide 119 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rdx), 5⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op4889542428_eq t5 h.live]
    exact .nil _
  have sec : t3.regs.rax = BitVec.ofNat 64 (us / 1000000) := by
    change ((Value.divPairU .q 0 u.regs.rax 1000000).getD (0,0)).1 = _
    rw [divideLow _ _ (by decide),Option.getD_some,v]
    exact (ShellWait.parts us ok).1
  have ns : t5.regs.rdx = BitVec.ofNat 64 (us % 1000000 * 1000) := by
    change (Value.imulPair .q ((Value.divPairU .q 0 u.regs.rax 1000000).getD (0,0)).2 1000).1 = _
    rw [scaledMillis,divideLow _ _ (by decide),Option.getD_some,v]
    exact (ShellWait.parts us ok).2.1
  obtain ⟨fr,times⟩ := writeTimeout (m := u.mem) (z := t6.mem) g us _ _ sec ns (by
    change (u.mem.writeSize .q (u.regs.rsp+32) t3.regs.rax).writeSize .q (u.regs.rsp+40) t5.regs.rdx = _
    rw [h.sp,show p.frame .wait (profile .linux)+40 = p.frame .wait (profile .linux)+32+8 by
      simp [BitVec.add_assoc]]
    rfl)
  exact ⟨t6,run,⟨⟨MemoryFrame.trans h.broad (transientFrame fr),Stored.extend g h.stored fr,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,loc,times⟩

theorem convert_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (h : Armed .macos p s w u) (initPC : u.rip = plus p.entry 69)
    (us : Nat) (ok : us ≤ 60000000) (v : u.regs.rcx = BitVec.ofNat 64 us)
    :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.convertPlan p .macosX86) t ∧
      Armed .macos p s w t ∧ t.rip = plus p.entry 89 ∧ t.regs.r14 = BitVec.ofNat 64 (millis us) := by
  have g := e.geometry
  let t1 := op488d81e7030000 u
  have pc0 : u.rip = plus p.entry 69 := initPC
  have ev0 : observe u ⟨.lea .q .rax {base := some .rcx, disp := 999}, 7⟩ = ⟨plus p.entry 69,7,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op31d2 t1
  have pc1 : t1.rip = plus p.entry 76 := by
    change u.rip+7 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ = ⟨plus p.entry 76,2,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opb9e8030000 t2
  have pc2 : t2.rip = plus p.entry 78 := by
    change t1.rip+2 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .rcx) (.imm 1000), 5⟩ = ⟨plus p.entry 78,5,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op48f7f1 t3
  have pc3 : t3.rip = plus p.entry 83 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.muldiv .div .q (.reg .rcx), 3⟩ = ⟨plus p.entry 83,3,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op4989c6 t4
  have pc4 : t4.rip = plus p.entry 86 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .q (.reg .r14) (.reg .rax), 3⟩ = ⟨plus p.entry 86,3,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 89 := by
    change t4.rip+3 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 69 7 .none,cpu .wait .macosX86 p 76 2 .none,cpu .wait .macosX86 p 78 5 .none,cpu .wait .macosX86 p 83 3 .none,cpu .wait .macosX86 p 86 3 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 69 7 (by decide) (by decide) (by decide)
      ⟨.lea .q .rax {base := some .rcx, disp := 999}, 7⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488d81e7030000_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 76 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op31d2_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 78 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rcx) (.imm 1000), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opb9e8030000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 83 3 (by decide) (by decide) (by decide)
      ⟨.muldiv .div .q (.reg .rcx), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op48f7f1_eq t3 h.live ⟨_,divideLow _ 1000 (by decide)⟩]
    refine congrStep (bodyStep (t := t4) e h.broad 86 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r14) (.reg .rax), 3⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op4989c6_eq t4 h.live]
    exact .nil _
  refine ⟨t5,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,loc,?_⟩
  change ((Value.divPairU .q 0 (u.regs.rcx+999) 1000).getD (0,0)).1 = _
  rw [divideLow _ _ (by decide),Option.getD_some,v]
  exact ShellWait.roundMillis us ok

theorem convert_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (h : Armed .windows p s w u) (initPC : u.rip = plus p.entry 56)
    (us : Nat) (ok : us ≤ 60000000) (v : u.regs.rcx = BitVec.ofNat 64 us)
    :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.convertPlan p .windowsX86) t ∧
      Armed .windows p s w t ∧ t.rip = plus p.entry 76 ∧ t.regs.r14 = BitVec.ofNat 64 (millis us) := by
  have g := e.geometry
  let t1 := op488d81e7030000 u
  have pc0 : u.rip = plus p.entry 56 := initPC
  have ev0 : observe u ⟨.lea .q .rax {base := some .rcx, disp := 999}, 7⟩ = ⟨plus p.entry 56,7,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op31d2 t1
  have pc1 : t1.rip = plus p.entry 63 := by
    change u.rip+7 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ = ⟨plus p.entry 63,2,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opb9e8030000 t2
  have pc2 : t2.rip = plus p.entry 65 := by
    change t1.rip+2 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .rcx) (.imm 1000), 5⟩ = ⟨plus p.entry 65,5,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op48f7f1 t3
  have pc3 : t3.rip = plus p.entry 70 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.muldiv .div .q (.reg .rcx), 3⟩ = ⟨plus p.entry 70,3,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op4989c6 t4
  have pc4 : t4.rip = plus p.entry 73 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .q (.reg .r14) (.reg .rax), 3⟩ = ⟨plus p.entry 73,3,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 76 := by
    change t4.rip+3 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 56 7 .none,cpu .wait .windowsX86 p 63 2 .none,cpu .wait .windowsX86 p 65 5 .none,cpu .wait .windowsX86 p 70 3 .none,cpu .wait .windowsX86 p 73 3 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 56 7 (by decide) (by decide) (by decide)
      ⟨.lea .q .rax {base := some .rcx, disp := 999}, 7⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488d81e7030000_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 63 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op31d2_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 65 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rcx) (.imm 1000), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [opb9e8030000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 70 3 (by decide) (by decide) (by decide)
      ⟨.muldiv .div .q (.reg .rcx), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op48f7f1_eq t3 h.live ⟨_,divideLow _ 1000 (by decide)⟩]
    refine congrStep (bodyStep (t := t4) e h.broad 73 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r14) (.reg .rax), 3⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op4989c6_eq t4 h.live]
    exact .nil _
  refine ⟨t5,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,loc,?_⟩
  change ((Value.divPairU .q 0 (u.regs.rcx+999) 1000).getD (0,0)).1 = _
  rw [divideLow _ _ (by decide),Option.getD_some,v]
  exact ShellWait.roundMillis us ok

end Quic.ShellTime.X86_64.WaitProof
