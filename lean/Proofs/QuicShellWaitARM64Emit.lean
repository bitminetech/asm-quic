import Proofs.QuicShellWaitARM64Address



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


theorem emit_linux {l : Load .linuxArm} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) {us i : Nat}
    (h : Loop .linux p s w us i 160 u) (lt : i < w.sockets.length)
    (data : reg u 9 = w.sockets[i]) (addr : reg u 10 = row .linux p i) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 160 4 (.frame .write (96+8*i) 4),cpu .wait .linuxArm p 164 4 .none,cpu .wait .linuxArm p 168 4 (.frame .write (100+8*i) 4)] t ∧
      Armed .linux p s w t ∧ t.pc = plus p.entry 172 ∧ Timed .linux p us t ∧
      reg t 21 = BitVec.ofNat 64 w.sockets.length ∧
      reg t 22 = BitVec.ofNat 64 i ∧ Prefix .linux p w (i+1) t.mem := by
  have g := e.geometry
  have hi : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
  have a1 : reg u 10+0 = row .linux p i := by simpa using addr
  have a2 : reg u 10+4 = row .linux p i+4 := by
    rw [← addr] <;> simp [BitVec.add_assoc]
  have b1 : reg u 10+0 = plus (p.frame .wait .linuxArm) (96+8*i) := by
    rw [a1,rowAddress];rfl
  have b2 : reg u 10+4 = plus (p.frame .wait .linuxArm) (100+8*i) := by
    rw [a2,rowAddress]
    change plus (p.frame .wait .linuxArm) (96+8*i)+4 = _
    rw [show 100+8*i = (96+8*i)+4 by omega]
    simp [plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t1 := opb9000149 u
  have pc0 : u.pc = plus p.entry 160 := h.loc
  have ev0 : observe u (.str .W32 (.gpr 9) (.Offset (.gpr 10) 0)) = ⟨plus p.entry 160,4,Operand.data .wait .linuxArm p (.frame .write (96+8*i) 4)⟩ := by
    simp only [observe,pc0]
    change (⟨plus p.entry 160,4,[(.write,reg u 10+0,4)]⟩ : Event) = _
    rw [b1];rfl
  let t2 := op5280002b t1
  have pc1 : t1.pc = plus p.entry 164 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVZ (.gpr 11) 1 0) = ⟨plus p.entry 164,4,Operand.data .wait .linuxArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opb900054b t2
  have pc2 : t2.pc = plus p.entry 168 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.str .W32 (.gpr 11) (.Offset (.gpr 10) 4)) = ⟨plus p.entry 168,4,Operand.data .wait .linuxArm p (.frame .write (100+8*i) 4)⟩ := by
    simp only [observe,pc2]
    change (⟨plus p.entry 168,4,[(.write,reg u 10+4,4)]⟩ : Event) = _
    rw [b2];rfl
  have fr1 : MemoryFrame (Slice (row .linux p i) (Wait.stride .linux)) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.write32 (reg u 10+0) ((reg u 9).setWidth 32))
    rw [a1]
    refine writeFour _ _ _ ?_
    exact fun j hj => ⟨j,Nat.lt_of_lt_of_le hj (by decide),rfl⟩
  have part := MemoryFrame.weaken fr1 (rowInside (os := .linux) g hi)
  have wide := MemoryFrame.trans h.broad (transientFrame part)
  have grant1 : u.mem.canWrite (reg u 10+0) 4 = true := by
    rw [b1]
    exact (MemoryFrame.writeable h.broad _ _).trans (e.stackWrite _ _
      (g.room _ _ (by change 96+8*i+4 ≤ 160;omega) (by decide)))
  have grant2 : t2.mem.canWrite (reg t2 10+4) 4 = true := by
    change t1.mem.canWrite (reg u 10+4) 4 = true
    rw [b2]
    exact (MemoryFrame.writeable wide _ _).trans (e.stackWrite _ _
      (g.room _ _ (by change 100+8*i+4 ≤ 160;omega) (by decide)))
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxArm p 160 4 (.frame .write (96+8*i) 4),cpu .wait .linuxArm p 164 4 .none,cpu .wait .linuxArm p 168 4 (.frame .write (100+8*i) 4)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨40,by decide⟩
      (.str .W32 (.gpr 9) (.Offset (.gpr 10) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb9000149_eq _ u grant1]
    refine congrStep (bodyStep (t := t1) e wide ⟨41,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 11) 1 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op5280002b_eq _ t1]
    refine congrStep (bodyStep (t := t2) e wide ⟨42,by decide⟩
      (.str .W32 (.gpr 11) (.Offset (.gpr 10) 4)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opb900054b_eq _ t2 grant2]
    exact .nil _
  have pos : t3.pc = plus p.entry 172 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have out : t3.mem = makeRow .linux u.mem (row .linux p i) w.sockets[i] := by
    change (u.mem.write32 (reg u 10+0) ((reg u 9).setWidth 32)).write32 (reg u 10+4) 1 = _
    rw [a1,a2,data];rfl
  have patch : MemoryFrame (Slice (row .linux p i) (Wait.stride .linux)) u.mem t3.mem := by
    rw [out];exact makeFrame _ _ _ _
  have fr := MemoryFrame.weaken patch (rowInside (os := .linux) g hi)
  exact ⟨t3,run,⟨⟨MemoryFrame.trans h.broad (transientFrame fr),Stored.extend g h.stored fr,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,pos,
    timeAfterRow hi h.timed patch,h.count,h.idx,prefixStep hi lt h.rows out⟩

theorem emit_macos {l : Load .macosArm} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) {us i : Nat}
    (h : Loop .macos p s w us i 124 u) (lt : i < w.sockets.length)
    (data : reg u 9 = w.sockets[i]) (addr : reg u 10 = row .macos p i) :
    ∃ t, Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 124 4 (.frame .write (96+8*i) 4),cpu .wait .macosArm p 128 4 .none,cpu .wait .macosArm p 132 4 (.frame .write (100+8*i) 4)] t ∧
      Armed .macos p s w t ∧ t.pc = plus p.entry 136 ∧ Timed .macos p us t ∧
      reg t 21 = BitVec.ofNat 64 w.sockets.length ∧
      reg t 22 = BitVec.ofNat 64 i ∧ Prefix .macos p w (i+1) t.mem := by
  have g := e.geometry
  have hi : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
  have a1 : reg u 10+0 = row .macos p i := by simpa using addr
  have a2 : reg u 10+4 = row .macos p i+4 := by
    rw [← addr] <;> simp [BitVec.add_assoc]
  have b1 : reg u 10+0 = plus (p.frame .wait .macosArm) (96+8*i) := by
    rw [a1,rowAddress];rfl
  have b2 : reg u 10+4 = plus (p.frame .wait .macosArm) (100+8*i) := by
    rw [a2,rowAddress]
    change plus (p.frame .wait .macosArm) (96+8*i)+4 = _
    rw [show 100+8*i = (96+8*i)+4 by omega]
    simp [plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t1 := opb9000149 u
  have pc0 : u.pc = plus p.entry 124 := h.loc
  have ev0 : observe u (.str .W32 (.gpr 9) (.Offset (.gpr 10) 0)) = ⟨plus p.entry 124,4,Operand.data .wait .macosArm p (.frame .write (96+8*i) 4)⟩ := by
    simp only [observe,pc0]
    change (⟨plus p.entry 124,4,[(.write,reg u 10+0,4)]⟩ : Event) = _
    rw [b1];rfl
  let t2 := op5280002b t1
  have pc1 : t1.pc = plus p.entry 128 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVZ (.gpr 11) 1 0) = ⟨plus p.entry 128,4,Operand.data .wait .macosArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opb900054b t2
  have pc2 : t2.pc = plus p.entry 132 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.str .W32 (.gpr 11) (.Offset (.gpr 10) 4)) = ⟨plus p.entry 132,4,Operand.data .wait .macosArm p (.frame .write (100+8*i) 4)⟩ := by
    simp only [observe,pc2]
    change (⟨plus p.entry 132,4,[(.write,reg u 10+4,4)]⟩ : Event) = _
    rw [b2];rfl
  have fr1 : MemoryFrame (Slice (row .macos p i) (Wait.stride .macos)) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.write32 (reg u 10+0) ((reg u 9).setWidth 32))
    rw [a1]
    refine writeFour _ _ _ ?_
    exact fun j hj => ⟨j,Nat.lt_of_lt_of_le hj (by decide),rfl⟩
  have part := MemoryFrame.weaken fr1 (rowInside (os := .macos) g hi)
  have wide := MemoryFrame.trans h.broad (transientFrame part)
  have grant1 : u.mem.canWrite (reg u 10+0) 4 = true := by
    rw [b1]
    exact (MemoryFrame.writeable h.broad _ _).trans (e.stackWrite _ _
      (g.room _ _ (by change 96+8*i+4 ≤ 128;omega) (by decide)))
  have grant2 : t2.mem.canWrite (reg t2 10+4) 4 = true := by
    change t1.mem.canWrite (reg u 10+4) 4 = true
    rw [b2]
    exact (MemoryFrame.writeable wide _ _).trans (e.stackWrite _ _
      (g.room _ _ (by change 100+8*i+4 ≤ 128;omega) (by decide)))
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosArm p 124 4 (.frame .write (96+8*i) 4),cpu .wait .macosArm p 128 4 .none,cpu .wait .macosArm p 132 4 (.frame .write (100+8*i) 4)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨31,by decide⟩
      (.str .W32 (.gpr 9) (.Offset (.gpr 10) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opb9000149_eq _ u grant1]
    refine congrStep (bodyStep (t := t1) e wide ⟨32,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 11) 1 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op5280002b_eq _ t1]
    refine congrStep (bodyStep (t := t2) e wide ⟨33,by decide⟩
      (.str .W32 (.gpr 11) (.Offset (.gpr 10) 4)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opb900054b_eq _ t2 grant2]
    exact .nil _
  have pos : t3.pc = plus p.entry 136 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have out : t3.mem = makeRow .macos u.mem (row .macos p i) w.sockets[i] := by
    change (u.mem.write32 (reg u 10+0) ((reg u 9).setWidth 32)).write32 (reg u 10+4) 1 = _
    rw [a1,a2,data];rfl
  have patch : MemoryFrame (Slice (row .macos p i) (Wait.stride .macos)) u.mem t3.mem := by
    rw [out];exact makeFrame _ _ _ _
  have fr := MemoryFrame.weaken patch (rowInside (os := .macos) g hi)
  exact ⟨t3,run,⟨⟨MemoryFrame.trans h.broad (transientFrame fr),Stored.extend g h.stored fr,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,pos,
    h.timed,h.count,h.idx,prefixStep hi lt h.rows out⟩

theorem emit_windows {l : Load .windowsArm} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 120 u) (lt : i < w.sockets.length)
    (data : reg u 9 = w.sockets[i]) (addr : reg u 10 = row .windows p i) :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 120 4 (.frame .write (96+16*i) 8),cpu .wait .windowsArm p 124 4 .none,cpu .wait .windowsArm p 128 4 (.frame .write (104+16*i) 4)] t ∧
      Armed .windows p s w t ∧ t.pc = plus p.entry 132 ∧ Timed .windows p us t ∧
      reg t 21 = BitVec.ofNat 64 w.sockets.length ∧
      reg t 22 = BitVec.ofNat 64 i ∧ Prefix .windows p w (i+1) t.mem := by
  have g := e.geometry
  have hi : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
  have a1 : reg u 10+0 = row .windows p i := by simpa using addr
  have a2 : reg u 10+8 = row .windows p i+8 := by
    rw [← addr] <;> simp [BitVec.add_assoc]
  have b1 : reg u 10+0 = plus (p.frame .wait .windowsArm) (96+16*i) := by
    rw [a1,rowAddress];rfl
  have b2 : reg u 10+8 = plus (p.frame .wait .windowsArm) (104+16*i) := by
    rw [a2,rowAddress]
    change plus (p.frame .wait .windowsArm) (96+16*i)+8 = _
    rw [show 104+16*i = (96+16*i)+8 by omega]
    simp [plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t1 := opf9000149 u
  have pc0 : u.pc = plus p.entry 120 := h.loc
  have ev0 : observe u (.str .X64 (.gpr 9) (.Offset (.gpr 10) 0)) = ⟨plus p.entry 120,4,Operand.data .wait .windowsArm p (.frame .write (96+16*i) 8)⟩ := by
    simp only [observe,pc0]
    change (⟨plus p.entry 120,4,[(.write,reg u 10+0,8)]⟩ : Event) = _
    rw [b1];rfl
  let t2 := op5280200b t1
  have pc1 : t1.pc = plus p.entry 124 := by
    change u.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.moveWide .W32 .MOVZ (.gpr 11) 256 0) = ⟨plus p.entry 124,4,Operand.data .wait .windowsArm p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := opb900094b t2
  have pc2 : t2.pc = plus p.entry 128 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.str .W32 (.gpr 11) (.Offset (.gpr 10) 8)) = ⟨plus p.entry 128,4,Operand.data .wait .windowsArm p (.frame .write (104+16*i) 4)⟩ := by
    simp only [observe,pc2]
    change (⟨plus p.entry 128,4,[(.write,reg u 10+8,4)]⟩ : Event) = _
    rw [b2];rfl
  have fr1 : MemoryFrame (Slice (row .windows p i) (Wait.stride .windows)) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.write64 (reg u 10+0) (reg u 9))
    rw [a1]
    refine MemoryFrame.word _ _ _ ?_
    exact fun j hj => ⟨j,Nat.lt_of_lt_of_le hj (by decide),rfl⟩
  have part := MemoryFrame.weaken fr1 (rowInside (os := .windows) g hi)
  have wide := MemoryFrame.trans h.broad (transientFrame part)
  have grant1 : u.mem.canWrite (reg u 10+0) 8 = true := by
    rw [b1]
    exact (MemoryFrame.writeable h.broad _ _).trans (e.stackWrite _ _
      (g.room _ _ (by change 96+16*i+8 ≤ 160;omega) (by decide)))
  have grant2 : t2.mem.canWrite (reg t2 10+8) 4 = true := by
    change t1.mem.canWrite (reg u 10+8) 4 = true
    rw [b2]
    exact (MemoryFrame.writeable wide _ _).trans (e.stackWrite _ _
      (g.room _ _ (by change 104+16*i+4 ≤ 160;omega) (by decide)))
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsArm p 120 4 (.frame .write (96+16*i) 8),cpu .wait .windowsArm p 124 4 .none,cpu .wait .windowsArm p 128 4 (.frame .write (104+16*i) 4)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad ⟨30,by decide⟩
      (.str .X64 (.gpr 9) (.Offset (.gpr 10) 0)) (by rfl) pc0 h.live (by intro h;cases h) ?_) ev0
    rw [opf9000149_eq _ u grant1]
    refine congrStep (bodyStep (t := t1) e wide ⟨31,by decide⟩
      (.moveWide .W32 .MOVZ (.gpr 11) 256 0) (by rfl) pc1 h.live (by intro h;cases h) ?_) ev1
    rw [op5280200b_eq _ t1]
    refine congrStep (bodyStep (t := t2) e wide ⟨32,by decide⟩
      (.str .W32 (.gpr 11) (.Offset (.gpr 10) 8)) (by rfl) pc2 h.live (by intro h;cases h) ?_) ev2
    rw [opb900094b_eq _ t2 grant2]
    exact .nil _
  have pos : t3.pc = plus p.entry 132 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have out : t3.mem = makeRow .windows u.mem (row .windows p i) w.sockets[i] := by
    change (u.mem.write64 (reg u 10+0) (reg u 9)).write32 (reg u 10+8) 256 = _
    rw [a1,a2,data];rfl
  have patch : MemoryFrame (Slice (row .windows p i) (Wait.stride .windows)) u.mem t3.mem := by
    rw [out];exact makeFrame _ _ _ _
  have fr := MemoryFrame.weaken patch (rowInside (os := .windows) g hi)
  exact ⟨t3,run,⟨⟨MemoryFrame.trans h.broad (transientFrame fr),Stored.extend g h.stored fr,h.live,h.sp,h.x18,h.vec,h.tp⟩,h.arg,h.deadline⟩,pos,
    h.timed,h.count,h.idx,prefixStep hi lt h.rows out⟩

end Quic.ShellTime.ARM64.WaitProof
