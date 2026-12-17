import Proofs.QuicShellWaitX86Address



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


theorem emit_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w) {us i : Nat}
    (h : Loop .linux p s w us i 145 u) (lt : i < w.sockets.length)
    (data : u.regs.rax = w.sockets[i]) (addr : u.regs.rsp+u.regs.r13*8 = row .linux p i) :
    ∃ t, Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 145 4 (.frame .write (0+8*i) 4),cpu .wait .linuxX86 p 149 9 (.frame .write (4+8*i) 4)] t ∧
      Armed .linux p s w t ∧ t.rip = plus p.entry 158 ∧ Timed .linux p us t ∧
      t.regs.r12 = BitVec.ofNat 64 w.sockets.length ∧
      t.regs.r13 = BitVec.ofNat 64 i ∧ Prefix .linux p w (i+1) t.mem := by
  have g := e.geometry
  have hi : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
  have a1 : u.regs.rsp+u.regs.r13*8+0 = row .linux p i := by simpa using addr
  have a2 : u.regs.rsp+u.regs.r13*8+4 = row .linux p i+4 := by
    rw [← addr] <;> simp [BitVec.add_assoc]
  have b1 : u.regs.rsp+u.regs.r13*8+0 = plus (p.frame .wait .linuxX86) (0+8*i) := by
    rw [a1,rowAddress];rfl
  have b2 : u.regs.rsp+u.regs.r13*8+4 = plus (p.frame .wait .linuxX86) (4+8*i) := by
    rw [a2,rowAddress]
    change plus (p.frame .wait .linuxX86) (0+8*i)+4 = _
    rw [show 4+8*i = (0+8*i)+4 by omega]
    simp [plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t1 := op428904ec u
  have pc0 : u.rip = plus p.entry 145 := h.loc
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rsp, index := some .r13, scale := .s8}) (.reg .rax), 4⟩ = ⟨plus p.entry 145,4,Operand.data .wait .linuxX86 p (.frame .write (0+8*i) 4)⟩ := by
    simp only [observe,pc0]
    change (⟨plus p.entry 145,4,[(.write,u.regs.rsp+u.regs.r13*8+0,4)]⟩ : Event) = _
    rw [b1];rfl
  let t2 := op42c744ec0401000000 t1
  have pc1 : t1.rip = plus p.entry 149 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.mem {base := some .rsp, index := some .r13, scale := .s8, disp := 4}) (.imm 1), 9⟩ = ⟨plus p.entry 149,9,Operand.data .wait .linuxX86 p (.frame .write (4+8*i) 4)⟩ := by
    simp only [observe,pc1]
    change (⟨plus p.entry 149,9,[(.write,u.regs.rsp+u.regs.r13*8+4,4)]⟩ : Event) = _
    rw [b2];rfl
  have fr1 : MemoryFrame (Slice (row .linux p i) (Wait.stride .linux)) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .d (u.regs.rsp+u.regs.r13*8+0) (Value.trunc .d u.regs.rax))
    rw [a1]
    refine writeFour _ _ _ ?_
    exact fun j hj => ⟨j,Nat.lt_of_lt_of_le hj (by decide),rfl⟩
  have part := MemoryFrame.weaken fr1 (rowInside (os := .linux) g hi)
  have wide := MemoryFrame.trans h.broad (transientFrame part)
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 145 4 (.frame .write (0+8*i) 4),cpu .wait .linuxX86 p 149 9 (.frame .write (4+8*i) 4)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 145 4 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, index := some .r13, scale := .s8}) (.reg .rax), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op428904ec_eq u h.live]
    refine congrStep (bodyStep (t := t1) e wide 149 9 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, index := some .r13, scale := .s8, disp := 4}) (.imm 1), 9⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op42c744ec0401000000_eq t1 h.live]
    exact .nil _
  have pos : t2.rip = plus p.entry 158 := by
    change t1.rip+9 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have out : t2.mem = makeRow .linux u.mem (row .linux p i) w.sockets[i] := by
    change (u.mem.writeSize .d (u.regs.rsp+u.regs.r13*8+0) (Value.trunc .d u.regs.rax)).writeSize .d (u.regs.rsp+u.regs.r13*8+4) 1 = _
    rw [a1,a2,data];rfl
  have patch : MemoryFrame (Slice (row .linux p i) (Wait.stride .linux)) u.mem t2.mem := by
    rw [out];exact makeFrame _ _ _ _
  have fr := MemoryFrame.weaken patch (rowInside (os := .linux) g hi)
  exact ⟨t2,run,⟨⟨MemoryFrame.trans h.broad (transientFrame fr),Stored.extend g h.stored fr,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,pos,
    timeAfterRow hi h.timed patch,h.count,h.idx,prefixStep hi lt h.rows out⟩

theorem emit_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w) {us i : Nat}
    (h : Loop .macos p s w us i 110 u) (lt : i < w.sockets.length)
    (data : u.regs.rax = w.sockets[i]) (addr : u.regs.rsp+u.regs.r13*8 = row .macos p i) :
    ∃ t, Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 110 4 (.frame .write (0+8*i) 4),cpu .wait .macosX86 p 114 9 (.frame .write (4+8*i) 4)] t ∧
      Armed .macos p s w t ∧ t.rip = plus p.entry 123 ∧ Timed .macos p us t ∧
      t.regs.r12 = BitVec.ofNat 64 w.sockets.length ∧
      t.regs.r13 = BitVec.ofNat 64 i ∧ Prefix .macos p w (i+1) t.mem := by
  have g := e.geometry
  have hi : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
  have a1 : u.regs.rsp+u.regs.r13*8+0 = row .macos p i := by simpa using addr
  have a2 : u.regs.rsp+u.regs.r13*8+4 = row .macos p i+4 := by
    rw [← addr] <;> simp [BitVec.add_assoc]
  have b1 : u.regs.rsp+u.regs.r13*8+0 = plus (p.frame .wait .macosX86) (0+8*i) := by
    rw [a1,rowAddress];rfl
  have b2 : u.regs.rsp+u.regs.r13*8+4 = plus (p.frame .wait .macosX86) (4+8*i) := by
    rw [a2,rowAddress]
    change plus (p.frame .wait .macosX86) (0+8*i)+4 = _
    rw [show 4+8*i = (0+8*i)+4 by omega]
    simp [plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t1 := op428904ec u
  have pc0 : u.rip = plus p.entry 110 := h.loc
  have ev0 : observe u ⟨.mov .d (.mem {base := some .rsp, index := some .r13, scale := .s8}) (.reg .rax), 4⟩ = ⟨plus p.entry 110,4,Operand.data .wait .macosX86 p (.frame .write (0+8*i) 4)⟩ := by
    simp only [observe,pc0]
    change (⟨plus p.entry 110,4,[(.write,u.regs.rsp+u.regs.r13*8+0,4)]⟩ : Event) = _
    rw [b1];rfl
  let t2 := op42c744ec0401000000 t1
  have pc1 : t1.rip = plus p.entry 114 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.mem {base := some .rsp, index := some .r13, scale := .s8, disp := 4}) (.imm 1), 9⟩ = ⟨plus p.entry 114,9,Operand.data .wait .macosX86 p (.frame .write (4+8*i) 4)⟩ := by
    simp only [observe,pc1]
    change (⟨plus p.entry 114,9,[(.write,u.regs.rsp+u.regs.r13*8+4,4)]⟩ : Event) = _
    rw [b2];rfl
  have fr1 : MemoryFrame (Slice (row .macos p i) (Wait.stride .macos)) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .d (u.regs.rsp+u.regs.r13*8+0) (Value.trunc .d u.regs.rax))
    rw [a1]
    refine writeFour _ _ _ ?_
    exact fun j hj => ⟨j,Nat.lt_of_lt_of_le hj (by decide),rfl⟩
  have part := MemoryFrame.weaken fr1 (rowInside (os := .macos) g hi)
  have wide := MemoryFrame.trans h.broad (transientFrame part)
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 110 4 (.frame .write (0+8*i) 4),cpu .wait .macosX86 p 114 9 (.frame .write (4+8*i) 4)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 110 4 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, index := some .r13, scale := .s8}) (.reg .rax), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op428904ec_eq u h.live]
    refine congrStep (bodyStep (t := t1) e wide 114 9 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, index := some .r13, scale := .s8, disp := 4}) (.imm 1), 9⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op42c744ec0401000000_eq t1 h.live]
    exact .nil _
  have pos : t2.rip = plus p.entry 123 := by
    change t1.rip+9 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have out : t2.mem = makeRow .macos u.mem (row .macos p i) w.sockets[i] := by
    change (u.mem.writeSize .d (u.regs.rsp+u.regs.r13*8+0) (Value.trunc .d u.regs.rax)).writeSize .d (u.regs.rsp+u.regs.r13*8+4) 1 = _
    rw [a1,a2,data];rfl
  have patch : MemoryFrame (Slice (row .macos p i) (Wait.stride .macos)) u.mem t2.mem := by
    rw [out];exact makeFrame _ _ _ _
  have fr := MemoryFrame.weaken patch (rowInside (os := .macos) g hi)
  exact ⟨t2,run,⟨⟨MemoryFrame.trans h.broad (transientFrame fr),Stored.extend g h.stored fr,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,pos,
    h.timed,h.count,h.idx,prefixStep hi lt h.rows out⟩

theorem emit_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w) {us i : Nat}
    (h : Loop .windows p s w us i 104 u) (lt : i < w.sockets.length)
    (data : u.regs.rax = w.sockets[i]) (addr : u.regs.rsp+u.regs.rcx+48 = row .windows p i) :
    ∃ t, Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 104 5 (.frame .write (48+16*i) 8),cpu .wait .windowsX86 p 109 8 (.frame .write (56+16*i) 4)] t ∧
      Armed .windows p s w t ∧ t.rip = plus p.entry 117 ∧ Timed .windows p us t ∧
      t.regs.r12 = BitVec.ofNat 64 w.sockets.length ∧
      t.regs.r13 = BitVec.ofNat 64 i ∧ Prefix .windows p w (i+1) t.mem := by
  have g := e.geometry
  have hi : i < 4 := Nat.lt_of_lt_of_le lt input.permitted.1
  have a1 : u.regs.rsp+u.regs.rcx+48 = row .windows p i := by simpa using addr
  have a2 : u.regs.rsp+u.regs.rcx+56 = row .windows p i+8 := by
    rw [← addr] <;> simp [BitVec.add_assoc]
  have b1 : u.regs.rsp+u.regs.rcx+48 = plus (p.frame .wait .windowsX86) (48+16*i) := by
    rw [a1,rowAddress];rfl
  have b2 : u.regs.rsp+u.regs.rcx+56 = plus (p.frame .wait .windowsX86) (56+16*i) := by
    rw [a2,rowAddress]
    change plus (p.frame .wait .windowsX86) (48+16*i)+8 = _
    rw [show 56+16*i = (48+16*i)+8 by omega]
    simp [plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t1 := op4889440c30 u
  have pc0 : u.rip = plus p.entry 104 := h.loc
  have ev0 : observe u ⟨.mov .q (.mem {base := some .rsp, index := some .rcx, disp := 48}) (.reg .rax), 5⟩ = ⟨plus p.entry 104,5,Operand.data .wait .windowsX86 p (.frame .write (48+16*i) 8)⟩ := by
    simp only [observe,pc0]
    change (⟨plus p.entry 104,5,[(.write,u.regs.rsp+u.regs.rcx*1+48,8)]⟩ : Event) = _
    rw [show u.regs.rcx*1 = u.regs.rcx by simp,b1];rfl
  let t2 := opc7440c3800010000 t1
  have pc1 : t1.rip = plus p.entry 109 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.mem {base := some .rsp, index := some .rcx, disp := 56}) (.imm 256), 8⟩ = ⟨plus p.entry 109,8,Operand.data .wait .windowsX86 p (.frame .write (56+16*i) 4)⟩ := by
    simp only [observe,pc1]
    change (⟨plus p.entry 109,8,[(.write,u.regs.rsp+u.regs.rcx*1+56,4)]⟩ : Event) = _
    rw [show u.regs.rcx*1 = u.regs.rcx by simp,b2];rfl
  have fr1 : MemoryFrame (Slice (row .windows p i) (Wait.stride .windows)) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp+u.regs.rcx+48) u.regs.rax)
    rw [a1]
    refine MemoryFrame.word _ _ _ ?_
    exact fun j hj => ⟨j,Nat.lt_of_lt_of_le hj (by decide),rfl⟩
  have part := MemoryFrame.weaken fr1 (rowInside (os := .windows) g hi)
  have wide := MemoryFrame.trans h.broad (transientFrame part)
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 104 5 (.frame .write (48+16*i) 8),cpu .wait .windowsX86 p 109 8 (.frame .write (56+16*i) 4)] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 104 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, index := some .rcx, disp := 48}) (.reg .rax), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4889440c30_eq u h.live]
    refine congrStep (bodyStep (t := t1) e wide 109 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, index := some .rcx, disp := 56}) (.imm 256), 8⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opc7440c3800010000_eq t1 h.live]
    exact .nil _
  have pos : t2.rip = plus p.entry 117 := by
    change t1.rip+8 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have out : t2.mem = makeRow .windows u.mem (row .windows p i) w.sockets[i] := by
    change (u.mem.writeSize .q (u.regs.rsp+u.regs.rcx+48) u.regs.rax).writeSize .d (u.regs.rsp+u.regs.rcx+56) 256 = _
    rw [a1,a2,data];rfl
  have patch : MemoryFrame (Slice (row .windows p i) (Wait.stride .windows)) u.mem t2.mem := by
    rw [out];exact makeFrame _ _ _ _
  have fr := MemoryFrame.weaken patch (rowInside (os := .windows) g hi)
  exact ⟨t2,run,⟨⟨MemoryFrame.trans h.broad (transientFrame fr),Stored.extend g h.stored fr,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,pos,
    h.timed,h.count,h.idx,prefixStep hi lt h.rows out⟩

end Quic.ShellTime.X86_64.WaitProof
