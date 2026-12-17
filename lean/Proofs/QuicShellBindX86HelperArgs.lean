import Proofs.QuicShellBindX86HelperEntry

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellBind (Report Outcome)
variable {r : Report} {d : Option Word} {o : Outcome} {target back : Word}

theorem wordOther (m : Mem) (p q v : Word)
    (apart : ∀ i < 8, ∀ j < 8, q + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    (m.writeSize .q p v).readSize .q q = m.readSize .q q := by
  have fm : MemoryFrame (ShellSockaddr.Within p 8) m (m.writeSize .q p v) :=
    MemoryFrame.word _ _ _ fun i h => ⟨i,h,rfl⟩
  exact MemoryFrame.read64 fm q (fun i hi ⟨j,hj,eq⟩ => apart i hi j hj eq)

theorem prep_mode {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 114 r (some fd)) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 114 4 (.frame .write 0 8),cpu .bind .macosX86 p 118 9 (.frame .write 8 8),cpu .bind .macosX86 p 127 9 (.frame .write 16 8),cpu .bind .macosX86 p 136 4 .none,cpu .bind .macosX86 p 140 5 .none] t ∧
      Positioned .macos p s t 145 r (some fd) ∧
      (t.regs.rdi = addr .macosX86 p ∧ t.regs.rsi = addr .macosX86 p+24) ∧
      t.mem.readSize .q (addr .macosX86 p) = fd ∧ t.mem.readSize .q (addr .macosX86 p+8) = 4 ∧ t.mem.readSize .q (addr .macosX86 p+16) = 4 := by
  have g := e.geometry
  let t1 := op4c892c24 u
  have pc0 : u.rip = plus p.entry 114 := h.here
  have ev0 : observe u ⟨.mov .q (.mem {base := some .rsp}) (.reg .r13), 4⟩ = ⟨plus p.entry 114,4,Operand.data .bind .macosX86 p (.frame .write 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .macosX86 from h.sp,plus]
  let t2 := op48c744240804000000 t1
  have pc1 : t1.rip = plus p.entry 118 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 4), 9⟩ = ⟨plus p.entry 118,9,Operand.data .bind .macosX86 p (.frame .write 8 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t1.regs.rsp = p.frame .bind .macosX86 from h.sp,plus]
  let t3 := op48c744241004000000 t2
  have pc2 : t2.rip = plus p.entry 127 := by
    change t1.rip+9 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 4), 9⟩ = ⟨plus p.entry 127,9,Operand.data .bind .macosX86 p (.frame .write 16 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t2.regs.rsp = p.frame .bind .macosX86 from h.sp,plus]
  let t4 := op488d3c24 t3
  have pc3 : t3.rip = plus p.entry 136 := by
    change t2.rip+9 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .rdi {base := some .rsp}, 4⟩ = ⟨plus p.entry 136,4,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op488d742418 t4
  have pc4 : t4.rip = plus p.entry 140 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ = ⟨plus p.entry 140,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have wr0 : t1.mem = u.mem.writeSize .q (u.regs.rsp+0) (u.regs.r13) := rfl
  have mem0 : MemoryFrame (transient .macos p) u.mem t1.mem := by
    rw [wr0,h.sp]
    exact MemoryFrame.word _ _ _ (fun a ha => scratchSafe g (off := 0) (n := 8)
      ⟨by decide,by decide⟩ _ ⟨a,ha,rfl⟩)
  obtain ⟨wide0,stored0,draft0⟩ := h.stack g (mem0)
  have wr1 : t2.mem = t1.mem.writeSize .q (u.regs.rsp+8) (4) := rfl
  have mem1 : MemoryFrame (transient .macos p) t1.mem t2.mem := by
    rw [wr1,h.sp]
    exact MemoryFrame.word _ _ _ (fun a ha => scratchSafe g (off := 8) (n := 8)
      ⟨by decide,by decide⟩ _ ⟨a,ha,rfl⟩)
  obtain ⟨wide1,stored1,draft1⟩ := h.stack g (MemoryFrame.trans (mem0) mem1)
  have wr2 : t3.mem = t2.mem.writeSize .q (u.regs.rsp+16) (4) := rfl
  have mem2 : MemoryFrame (transient .macos p) t2.mem t3.mem := by
    rw [wr2,h.sp]
    exact MemoryFrame.word _ _ _ (fun a ha => scratchSafe g (off := 16) (n := 8)
      ⟨by decide,by decide⟩ _ ⟨a,ha,rfl⟩)
  obtain ⟨wide2,stored2,draft2⟩ := h.stack g (MemoryFrame.trans (MemoryFrame.trans (mem0) mem1) mem2)
  have here : t5.rip = plus p.entry 145 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  refine ⟨t5,?_,⟨⟨wide2,stored2,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft2⟩,here⟩,?_,?_ ,?_ ,?_ ⟩
  · refine congrStep (bodyStep (t := u) e h.broad 114 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp}) (.reg .r13), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c892c24_eq u h.live]
    refine congrStep (bodyStep (t := t1) e wide0 118 9 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 4), 9⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op48c744240804000000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e wide1 127 9 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 4), 9⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48c744241004000000_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e wide2 136 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp}, 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op488d3c24_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e wide2 140 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op488d742418_eq t4 h.live]
    exact .nil _
  · change u.regs.rsp = addr .macosX86 p ∧ u.regs.rsp+24 = addr .macosX86 p+24
    rw [h.sp]
    simp [addr,addrOffset,plus,BitVec.add_assoc] <;> rfl
  · change t3.mem.readSize .q (addr .macosX86 p) = _
    rw [wr2,h.sp,wordOther]
    case apart =>
      intro i hi j hj
      change p.frame .bind .macosX86+0+BitVec.ofNat 64 i ≠
        p.frame .bind .macosX86+16+BitVec.ofNat 64 j
      bv_omega
    rw [wr1,h.sp,wordOther]
    case apart =>
      intro i hi j hj
      change p.frame .bind .macosX86+0+BitVec.ofNat 64 i ≠
        p.frame .bind .macosX86+8+BitVec.ofNat 64 j
      bv_omega
    rw [wr0,h.sp]
    simp only [addr,addrOffset,plus,BitVec.add_assoc]
    exact (Quic.DerIntGet.X86_64.readWordWrite _ _ _).trans (h.handle fd rfl)
  · change t3.mem.readSize .q (addr .macosX86 p+8) = _
    rw [wr2,h.sp,wordOther]
    case apart =>
      intro i hi j hj
      change p.frame .bind .macosX86+0+8+BitVec.ofNat 64 i ≠
        p.frame .bind .macosX86+16+BitVec.ofNat 64 j
      bv_omega
    rw [wr1,h.sp]
    simp only [addr,addrOffset,plus,BitVec.add_assoc]
    exact Quic.DerIntGet.X86_64.readWordWrite _ _ _
  · change t3.mem.readSize .q (addr .macosX86 p+16) = _
    rw [wr2,h.sp]
    simp only [addr,addrOffset,plus,BitVec.add_assoc]
    exact Quic.DerIntGet.X86_64.readWordWrite _ _ _

theorem prep_flag {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 171 r (some fd))
    (saved : u.mem.readSize .q (addr .macosX86 p) = fd) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 171 9 (.frame .write 8 8),cpu .bind .macosX86 p 180 9 (.frame .write 16 8),cpu .bind .macosX86 p 189 4 .none,cpu .bind .macosX86 p 193 5 .none] t ∧
      Positioned .macos p s t 198 r (some fd) ∧
      (t.regs.rdi = addr .macosX86 p ∧ t.regs.rsi = addr .macosX86 p+24) ∧
      t.mem.readSize .q (addr .macosX86 p) = fd ∧ t.mem.readSize .q (addr .macosX86 p+8) = 2 ∧ t.mem.readSize .q (addr .macosX86 p+16) = 1 := by
  have g := e.geometry
  let t1 := op48c744240802000000 u
  have pc0 : u.rip = plus p.entry 171 := h.here
  have ev0 : observe u ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 2), 9⟩ = ⟨plus p.entry 171,9,Operand.data .bind .macosX86 p (.frame .write 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .macosX86 from h.sp,plus]
  let t2 := op48c744241001000000 t1
  have pc1 : t1.rip = plus p.entry 180 := by
    change u.rip+9 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 9⟩ = ⟨plus p.entry 180,9,Operand.data .bind .macosX86 p (.frame .write 16 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show t1.regs.rsp = p.frame .bind .macosX86 from h.sp,plus]
  let t3 := op488d3c24 t2
  have pc2 : t2.rip = plus p.entry 189 := by
    change t1.rip+9 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rdi {base := some .rsp}, 4⟩ = ⟨plus p.entry 189,4,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op488d742418 t3
  have pc3 : t3.rip = plus p.entry 193 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ = ⟨plus p.entry 193,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have wr1 : t1.mem = u.mem.writeSize .q (u.regs.rsp+8) (2) := rfl
  have mem1 : MemoryFrame (transient .macos p) u.mem t1.mem := by
    rw [wr1,h.sp]
    exact MemoryFrame.word _ _ _ (fun a ha => scratchSafe g (off := 8) (n := 8)
      ⟨by decide,by decide⟩ _ ⟨a,ha,rfl⟩)
  obtain ⟨wide1,stored1,draft1⟩ := h.stack g (mem1)
  have wr2 : t2.mem = t1.mem.writeSize .q (u.regs.rsp+16) (1) := rfl
  have mem2 : MemoryFrame (transient .macos p) t1.mem t2.mem := by
    rw [wr2,h.sp]
    exact MemoryFrame.word _ _ _ (fun a ha => scratchSafe g (off := 16) (n := 8)
      ⟨by decide,by decide⟩ _ ⟨a,ha,rfl⟩)
  obtain ⟨wide2,stored2,draft2⟩ := h.stack g (MemoryFrame.trans (mem1) mem2)
  have here : t4.rip = plus p.entry 198 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  refine ⟨t4,?_,⟨⟨wide2,stored2,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft2⟩,here⟩,?_,?_ ,?_ ,?_ ⟩
  · refine congrStep (bodyStep (t := u) e h.broad 171 9 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.imm 2), 9⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op48c744240802000000_eq u h.live]
    refine congrStep (bodyStep (t := t1) e wide1 180 9 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.imm 1), 9⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op48c744241001000000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e wide2 189 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp}, 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op488d3c24_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e wide2 193 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp, disp := 24}, 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op488d742418_eq t3 h.live]
    exact .nil _
  · change u.regs.rsp = addr .macosX86 p ∧ u.regs.rsp+24 = addr .macosX86 p+24
    rw [h.sp]
    simp [addr,addrOffset,plus,BitVec.add_assoc] <;> rfl
  · change t2.mem.readSize .q (addr .macosX86 p) = _
    rw [wr2,h.sp,wordOther]
    case apart =>
      intro i hi j hj
      change p.frame .bind .macosX86+0+BitVec.ofNat 64 i ≠
        p.frame .bind .macosX86+16+BitVec.ofNat 64 j
      bv_omega
    rw [wr1,h.sp,wordOther]
    case apart =>
      intro i hi j hj
      change p.frame .bind .macosX86+0+BitVec.ofNat 64 i ≠
        p.frame .bind .macosX86+8+BitVec.ofNat 64 j
      bv_omega
    exact saved
  · change t2.mem.readSize .q (addr .macosX86 p+8) = _
    rw [wr2,h.sp,wordOther]
    case apart =>
      intro i hi j hj
      change p.frame .bind .macosX86+0+8+BitVec.ofNat 64 i ≠
        p.frame .bind .macosX86+16+BitVec.ofNat 64 j
      bv_omega
    rw [wr1,h.sp]
    simp only [addr,addrOffset,plus,BitVec.add_assoc]
    exact Quic.DerIntGet.X86_64.readWordWrite _ _ _
  · change t2.mem.readSize .q (addr .macosX86 p+16) = _
    rw [wr2,h.sp]
    simp only [addr,addrOffset,plus,BitVec.add_assoc]
    exact Quic.DerIntGet.X86_64.readWordWrite _ _ _

theorem prep_reset {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 176 r (some fd)) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 176 5 (.frame .write 48 8),cpu .bind .windowsX86 p 181 5 .none,cpu .bind .windowsX86 p 186 5 .none] t ∧
      Positioned .windows p s t 191 r (some fd) ∧
      (t.regs.rdi = addr .windowsX86 p ∧ t.regs.rsi = addr .windowsX86 p+8) ∧
      t.mem.readSize .q (addr .windowsX86 p) = fd := by
  have g := e.geometry
  let t1 := op4c896c2430 u
  have pc0 : u.rip = plus p.entry 176 := h.here
  have ev0 : observe u ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r13), 5⟩ = ⟨plus p.entry 176,5,Operand.data .bind .windowsX86 p (.frame .write 48 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,show u.regs.rsp = p.frame .bind .windowsX86 from h.sp,plus]
  let t2 := op488d7c2430 t1
  have pc1 : t1.rip = plus p.entry 181 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ = ⟨plus p.entry 181,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op488d742438 t2
  have pc2 : t2.rip = plus p.entry 186 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩ = ⟨plus p.entry 186,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have wr0 : t1.mem = u.mem.writeSize .q (u.regs.rsp+48) (u.regs.r13) := rfl
  have mem0 : MemoryFrame (transient .windows p) u.mem t1.mem := by
    rw [wr0,h.sp]
    exact MemoryFrame.word _ _ _ (fun a ha => scratchSafe g (off := 48) (n := 8)
      ⟨by decide,by decide⟩ _ ⟨a,ha,rfl⟩)
  obtain ⟨wide0,stored0,draft0⟩ := h.stack g (mem0)
  have here : t3.rip = plus p.entry 191 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  refine ⟨t3,?_,⟨⟨wide0,stored0,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,
    ⟨h.ctx,h.input,h.output,h.handle,draft0⟩,here⟩,?_,?_ ⟩
  · refine congrStep (bodyStep (t := u) e h.broad 176 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r13), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c896c2430_eq u h.live]
    refine congrStep (bodyStep (t := t1) e wide0 181 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d7c2430_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e wide0 186 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp, disp := 56}, 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op488d742438_eq t2 h.live]
    exact .nil _
  · change u.regs.rsp+48 = addr .windowsX86 p ∧ u.regs.rsp+56 = addr .windowsX86 p+8
    rw [h.sp]
    simp [addr,addrOffset,plus,BitVec.add_assoc] <;> rfl
  · change t1.mem.readSize .q (addr .windowsX86 p) = _
    rw [wr0,h.sp]
    simp only [addr,addrOffset,plus,BitVec.add_assoc]
    exact (Quic.DerIntGet.X86_64.readWordWrite _ _ _).trans (h.handle fd rfl)

end Quic.ShellUDP.Bind.X86_64.BindProof
