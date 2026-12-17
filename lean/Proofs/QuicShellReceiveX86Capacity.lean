import Proofs.QuicShellReceiveX86Branches
import Proofs.QuicShellReceiveCapacity

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

theorem testB (a b : Word) (f : Flags) :
    Cc.b.eval (Flags.sub .q a b f) = decide (a.toNat < b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]

structure Space (os : OS) (p : Key) (s : Cpu) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (t : Cpu) : Prop
    extends LoopState os p s w past i off 65 t where
  handle : t.regs.r13 = fd
  room : off+2112 ≤ p.extent
  cursor : t.regs.rcx = BitVec.ofNat 64 off

theorem full_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (h : Selected .linux p s w past i off fd u)
    (fit : ¬ off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .linux p env) p.ret u (roomPlan p .linuxX86) t ∧
      LoopState .linux p s w past i off 174 t := by
  have g := e.geometry
  have low := h.log.minimum
  have high := h.log.high
  have list := h.list
  have cap : u.mem.readSize .q (u.regs.rbp+0) = BitVec.ofNat 64 p.extent := by
    rw [list];simp
    exact Option.some.inj h.log.header
  have used : u.mem.readSize .q (u.regs.rbp+16) = BitVec.ofNat 64 (off-w.offset) := by
    rw [list]
    exact Option.some.inj h.log.used
  have skip : u.mem.readSize .q (u.regs.rbp+8) = BitVec.ofNat 64 w.offset := by
    rw [list]
    exact Option.some.inj h.log.offset
  let t1 := op488b4500 u
  have pc0 : u.rip = plus p.entry 42 := h.pc
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩ = ⟨plus p.entry 42,4,Operand.data .receive .linuxX86 p (.part 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc]
  let t2 := op488b4d10 t1
  have pc1 : t1.rip = plus p.entry 46 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ = ⟨plus p.entry 46,4,Operand.data .receive .linuxX86 p (.part 16 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc,t1,op488b4500]
  let t3 := op48034d08 t2
  have pc2 : t2.rip = plus p.entry 50 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ = ⟨plus p.entry 50,4,Operand.data .receive .linuxX86 p (.part 8 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc,t1,op488b4500,t2,op488b4d10]
  let t4 := op4829c8 t3
  have pc3 : t3.rip = plus p.entry 54 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ = ⟨plus p.entry 54,3,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op483d40080000 t4
  have pc4 : t4.rip = plus p.entry 57 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.bin .cmp .q (.reg .rax) (.imm 2112), 6⟩ = ⟨plus p.entry 57,6,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 63 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 42 4 (.part 0 8),cpu .receive .linuxX86 p 46 4 (.part 16 8),cpu .receive .linuxX86 p 50 4 (.part 8 8),cpu .receive .linuxX86 p 54 3 .none,cpu .receive .linuxX86 p 57 6 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 42 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b4500_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 46 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488b4d10_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 50 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48034d08_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 54 3 (by decide) (by decide) (by decide)
      ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4829c8_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 57 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm 2112), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op483d40080000_eq t4 h.live]
    exact .nil _
  have test : Cc.b.eval t5.flags = true := by
    change Cc.b.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+0) - (u.mem.readSize .q (u.regs.rbp+16)+u.mem.readSize .q (u.regs.rbp+8))) (2112#64) t4.flags) = true
    rw [testB,cap,skip,used,BitVec.add_comm (BitVec.ofNat 64 (off-w.offset)),h.log.position,h.log.remaining g]
    change decide (p.extent-off < 2112) = _
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : Cpu := {t5 with rip := plus p.entry 174}
  have moved : op726d t5 = jump := by
    unfold op726d
    rw [test,loc]
    have valid : canonical (plus p.entry 174) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 174) (w := 1)
        (by change _ ≤ (image .receive .linuxX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 63+2+(109) = plus p.entry 174 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .linux p env) p.ret t5 [cpu .receive .linuxX86 p 63 2 .none] jump := by
    have ev : observe t5 ⟨.jcc .b 109, 2⟩ = ⟨plus p.entry 63,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t5) e h.broad 63 2 (by decide) (by decide) (by decide)
      ⟨.jcc .b 109, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op726d_eq t5 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem space_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (h : Selected .linux p s w past i off fd u)
    (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .linux p env) p.ret u (roomPlan p .linuxX86) t ∧
      Space .linux p s w past i off fd t := by
  have g := e.geometry
  have low := h.log.minimum
  have high := h.log.high
  have list := h.list
  have cap : u.mem.readSize .q (u.regs.rbp+0) = BitVec.ofNat 64 p.extent := by
    rw [list];simp
    exact Option.some.inj h.log.header
  have used : u.mem.readSize .q (u.regs.rbp+16) = BitVec.ofNat 64 (off-w.offset) := by
    rw [list]
    exact Option.some.inj h.log.used
  have skip : u.mem.readSize .q (u.regs.rbp+8) = BitVec.ofNat 64 w.offset := by
    rw [list]
    exact Option.some.inj h.log.offset
  let t1 := op488b4500 u
  have pc0 : u.rip = plus p.entry 42 := h.pc
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩ = ⟨plus p.entry 42,4,Operand.data .receive .linuxX86 p (.part 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc]
  let t2 := op488b4d10 t1
  have pc1 : t1.rip = plus p.entry 46 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ = ⟨plus p.entry 46,4,Operand.data .receive .linuxX86 p (.part 16 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc,t1,op488b4500]
  let t3 := op48034d08 t2
  have pc2 : t2.rip = plus p.entry 50 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ = ⟨plus p.entry 50,4,Operand.data .receive .linuxX86 p (.part 8 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc,t1,op488b4500,t2,op488b4d10]
  let t4 := op4829c8 t3
  have pc3 : t3.rip = plus p.entry 54 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ = ⟨plus p.entry 54,3,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op483d40080000 t4
  have pc4 : t4.rip = plus p.entry 57 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.bin .cmp .q (.reg .rax) (.imm 2112), 6⟩ = ⟨plus p.entry 57,6,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 63 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 42 4 (.part 0 8),cpu .receive .linuxX86 p 46 4 (.part 16 8),cpu .receive .linuxX86 p 50 4 (.part 8 8),cpu .receive .linuxX86 p 54 3 .none,cpu .receive .linuxX86 p 57 6 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 42 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b4500_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 46 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488b4d10_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 50 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48034d08_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 54 3 (by decide) (by decide) (by decide)
      ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4829c8_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 57 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm 2112), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op483d40080000_eq t4 h.live]
    exact .nil _
  have test : Cc.b.eval t5.flags = false := by
    change Cc.b.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+0) - (u.mem.readSize .q (u.regs.rbp+16)+u.mem.readSize .q (u.regs.rbp+8))) (2112#64) t4.flags) = false
    rw [testB,cap,skip,used,BitVec.add_comm (BitVec.ofNat 64 (off-w.offset)),h.log.position,h.log.remaining g]
    change decide (p.extent-off < 2112) = _
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : Cpu := {t5 with rip := plus p.entry 65}
  have moved : op726d t5 = jump := by
    unfold op726d
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .linux p env) p.ret t5 [cpu .receive .linuxX86 p 63 2 .none] jump := by
    have ev : observe t5 ⟨.jcc .b 109, 2⟩ = ⟨plus p.entry 63,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t5) e h.broad 63 2 (by decide) (by decide) (by decide)
      ⟨.jcc .b 109, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op726d_eq t5 h.live,moved]
    exact .nil _
  have cur : u.mem.readSize .q (u.regs.rbp+16)+u.mem.readSize .q (u.regs.rbp+8) = BitVec.ofNat 64 off := by
    rw [used,skip,BitVec.add_comm,h.log.position]
  exact ⟨jump,run.append edge,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩,h.handle,fit,cur⟩⟩


theorem full_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (h : Selected .macos p s w past i off fd u)
    (fit : ¬ off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .macos p env) p.ret u (roomPlan p .macosX86) t ∧
      LoopState .macos p s w past i off 168 t := by
  have g := e.geometry
  have low := h.log.minimum
  have high := h.log.high
  have list := h.list
  have cap : u.mem.readSize .q (u.regs.rbp+0) = BitVec.ofNat 64 p.extent := by
    rw [list];simp
    exact Option.some.inj h.log.header
  have used : u.mem.readSize .q (u.regs.rbp+16) = BitVec.ofNat 64 (off-w.offset) := by
    rw [list]
    exact Option.some.inj h.log.used
  have skip : u.mem.readSize .q (u.regs.rbp+8) = BitVec.ofNat 64 w.offset := by
    rw [list]
    exact Option.some.inj h.log.offset
  let t1 := op488b4500 u
  have pc0 : u.rip = plus p.entry 42 := h.pc
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩ = ⟨plus p.entry 42,4,Operand.data .receive .macosX86 p (.part 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc]
  let t2 := op488b4d10 t1
  have pc1 : t1.rip = plus p.entry 46 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ = ⟨plus p.entry 46,4,Operand.data .receive .macosX86 p (.part 16 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc,t1,op488b4500]
  let t3 := op48034d08 t2
  have pc2 : t2.rip = plus p.entry 50 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ = ⟨plus p.entry 50,4,Operand.data .receive .macosX86 p (.part 8 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc,t1,op488b4500,t2,op488b4d10]
  let t4 := op4829c8 t3
  have pc3 : t3.rip = plus p.entry 54 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ = ⟨plus p.entry 54,3,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op483d40080000 t4
  have pc4 : t4.rip = plus p.entry 57 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.bin .cmp .q (.reg .rax) (.imm 2112), 6⟩ = ⟨plus p.entry 57,6,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 63 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 42 4 (.part 0 8),cpu .receive .macosX86 p 46 4 (.part 16 8),cpu .receive .macosX86 p 50 4 (.part 8 8),cpu .receive .macosX86 p 54 3 .none,cpu .receive .macosX86 p 57 6 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 42 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b4500_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 46 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488b4d10_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 50 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48034d08_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 54 3 (by decide) (by decide) (by decide)
      ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4829c8_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 57 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm 2112), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op483d40080000_eq t4 h.live]
    exact .nil _
  have test : Cc.b.eval t5.flags = true := by
    change Cc.b.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+0) - (u.mem.readSize .q (u.regs.rbp+16)+u.mem.readSize .q (u.regs.rbp+8))) (2112#64) t4.flags) = true
    rw [testB,cap,skip,used,BitVec.add_comm (BitVec.ofNat 64 (off-w.offset)),h.log.position,h.log.remaining g]
    change decide (p.extent-off < 2112) = _
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : Cpu := {t5 with rip := plus p.entry 168}
  have moved : op7267 t5 = jump := by
    unfold op7267
    rw [test,loc]
    have valid : canonical (plus p.entry 168) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 168) (w := 1)
        (by change _ ≤ (image .receive .macosX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 63+2+(103) = plus p.entry 168 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .macos p env) p.ret t5 [cpu .receive .macosX86 p 63 2 .none] jump := by
    have ev : observe t5 ⟨.jcc .b 103, 2⟩ = ⟨plus p.entry 63,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t5) e h.broad 63 2 (by decide) (by decide) (by decide)
      ⟨.jcc .b 103, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7267_eq t5 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem space_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (h : Selected .macos p s w past i off fd u)
    (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .macos p env) p.ret u (roomPlan p .macosX86) t ∧
      Space .macos p s w past i off fd t := by
  have g := e.geometry
  have low := h.log.minimum
  have high := h.log.high
  have list := h.list
  have cap : u.mem.readSize .q (u.regs.rbp+0) = BitVec.ofNat 64 p.extent := by
    rw [list];simp
    exact Option.some.inj h.log.header
  have used : u.mem.readSize .q (u.regs.rbp+16) = BitVec.ofNat 64 (off-w.offset) := by
    rw [list]
    exact Option.some.inj h.log.used
  have skip : u.mem.readSize .q (u.regs.rbp+8) = BitVec.ofNat 64 w.offset := by
    rw [list]
    exact Option.some.inj h.log.offset
  let t1 := op488b4500 u
  have pc0 : u.rip = plus p.entry 42 := h.pc
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩ = ⟨plus p.entry 42,4,Operand.data .receive .macosX86 p (.part 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc]
  let t2 := op488b4d10 t1
  have pc1 : t1.rip = plus p.entry 46 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ = ⟨plus p.entry 46,4,Operand.data .receive .macosX86 p (.part 16 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc,t1,op488b4500]
  let t3 := op48034d08 t2
  have pc2 : t2.rip = plus p.entry 50 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ = ⟨plus p.entry 50,4,Operand.data .receive .macosX86 p (.part 8 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc,t1,op488b4500,t2,op488b4d10]
  let t4 := op4829c8 t3
  have pc3 : t3.rip = plus p.entry 54 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ = ⟨plus p.entry 54,3,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op483d40080000 t4
  have pc4 : t4.rip = plus p.entry 57 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.bin .cmp .q (.reg .rax) (.imm 2112), 6⟩ = ⟨plus p.entry 57,6,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 63 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 42 4 (.part 0 8),cpu .receive .macosX86 p 46 4 (.part 16 8),cpu .receive .macosX86 p 50 4 (.part 8 8),cpu .receive .macosX86 p 54 3 .none,cpu .receive .macosX86 p 57 6 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 42 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b4500_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 46 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488b4d10_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 50 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48034d08_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 54 3 (by decide) (by decide) (by decide)
      ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4829c8_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 57 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm 2112), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op483d40080000_eq t4 h.live]
    exact .nil _
  have test : Cc.b.eval t5.flags = false := by
    change Cc.b.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+0) - (u.mem.readSize .q (u.regs.rbp+16)+u.mem.readSize .q (u.regs.rbp+8))) (2112#64) t4.flags) = false
    rw [testB,cap,skip,used,BitVec.add_comm (BitVec.ofNat 64 (off-w.offset)),h.log.position,h.log.remaining g]
    change decide (p.extent-off < 2112) = _
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : Cpu := {t5 with rip := plus p.entry 65}
  have moved : op7267 t5 = jump := by
    unfold op7267
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .macos p env) p.ret t5 [cpu .receive .macosX86 p 63 2 .none] jump := by
    have ev : observe t5 ⟨.jcc .b 103, 2⟩ = ⟨plus p.entry 63,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t5) e h.broad 63 2 (by decide) (by decide) (by decide)
      ⟨.jcc .b 103, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7267_eq t5 h.live,moved]
    exact .nil _
  have cur : u.mem.readSize .q (u.regs.rbp+16)+u.mem.readSize .q (u.regs.rbp+8) = BitVec.ofNat 64 off := by
    rw [used,skip,BitVec.add_comm,h.log.position]
  exact ⟨jump,run.append edge,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩,h.handle,fit,cur⟩⟩


theorem full_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (h : Selected .windows p s w past i off fd u)
    (fit : ¬ off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .windows p env) p.ret u (roomPlan p .windowsX86) t ∧
      LoopState .windows p s w past i off 184 t := by
  have g := e.geometry
  have low := h.log.minimum
  have high := h.log.high
  have list := h.list
  have cap : u.mem.readSize .q (u.regs.rbp+0) = BitVec.ofNat 64 p.extent := by
    rw [list];simp
    exact Option.some.inj h.log.header
  have used : u.mem.readSize .q (u.regs.rbp+16) = BitVec.ofNat 64 (off-w.offset) := by
    rw [list]
    exact Option.some.inj h.log.used
  have skip : u.mem.readSize .q (u.regs.rbp+8) = BitVec.ofNat 64 w.offset := by
    rw [list]
    exact Option.some.inj h.log.offset
  let t1 := op488b4500 u
  have pc0 : u.rip = plus p.entry 42 := h.pc
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩ = ⟨plus p.entry 42,4,Operand.data .receive .windowsX86 p (.part 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc]
  let t2 := op488b4d10 t1
  have pc1 : t1.rip = plus p.entry 46 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ = ⟨plus p.entry 46,4,Operand.data .receive .windowsX86 p (.part 16 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc,t1,op488b4500]
  let t3 := op48034d08 t2
  have pc2 : t2.rip = plus p.entry 50 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ = ⟨plus p.entry 50,4,Operand.data .receive .windowsX86 p (.part 8 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc,t1,op488b4500,t2,op488b4d10]
  let t4 := op4829c8 t3
  have pc3 : t3.rip = plus p.entry 54 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ = ⟨plus p.entry 54,3,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op483d40080000 t4
  have pc4 : t4.rip = plus p.entry 57 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.bin .cmp .q (.reg .rax) (.imm 2112), 6⟩ = ⟨plus p.entry 57,6,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 63 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 42 4 (.part 0 8),cpu .receive .windowsX86 p 46 4 (.part 16 8),cpu .receive .windowsX86 p 50 4 (.part 8 8),cpu .receive .windowsX86 p 54 3 .none,cpu .receive .windowsX86 p 57 6 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 42 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b4500_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 46 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488b4d10_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 50 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48034d08_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 54 3 (by decide) (by decide) (by decide)
      ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4829c8_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 57 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm 2112), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op483d40080000_eq t4 h.live]
    exact .nil _
  have test : Cc.b.eval t5.flags = true := by
    change Cc.b.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+0) - (u.mem.readSize .q (u.regs.rbp+16)+u.mem.readSize .q (u.regs.rbp+8))) (2112#64) t4.flags) = true
    rw [testB,cap,skip,used,BitVec.add_comm (BitVec.ofNat 64 (off-w.offset)),h.log.position,h.log.remaining g]
    change decide (p.extent-off < 2112) = _
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : Cpu := {t5 with rip := plus p.entry 184}
  have moved : op7277 t5 = jump := by
    unfold op7277
    rw [test,loc]
    have valid : canonical (plus p.entry 184) = true := by
      apply e.canonicalCode
      have hit := offset_in g.code (inside_offset g.code (d := 184) (w := 1)
        (by change _ ≤ (image .receive .windowsX86).code.length; decide) (by decide))
        (show 0 < 1 by decide)
      exact .inl (by simpa [plus] using hit)
    rw [show plus p.entry 63+2+(119) = plus p.entry 184 by simp [plus,BitVec.add_assoc]]
    simp [Cpu.setRipChecked,valid,Cpu.setRip,jump]
  have edge : Segment (engine .windows p env) p.ret t5 [cpu .receive .windowsX86 p 63 2 .none] jump := by
    have ev : observe t5 ⟨.jcc .b 119, 2⟩ = ⟨plus p.entry 63,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t5) e h.broad 63 2 (by decide) (by decide) (by decide)
      ⟨.jcc .b 119, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7277_eq t5 h.live,moved]
    exact .nil _
  exact ⟨jump,run.append edge,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩⟩

theorem space_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (h : Selected .windows p s w past i off fd u)
    (fit : off+2112 ≤ p.extent) :
    ∃ t, Segment (engine .windows p env) p.ret u (roomPlan p .windowsX86) t ∧
      Space .windows p s w past i off fd t := by
  have g := e.geometry
  have low := h.log.minimum
  have high := h.log.high
  have list := h.list
  have cap : u.mem.readSize .q (u.regs.rbp+0) = BitVec.ofNat 64 p.extent := by
    rw [list];simp
    exact Option.some.inj h.log.header
  have used : u.mem.readSize .q (u.regs.rbp+16) = BitVec.ofNat 64 (off-w.offset) := by
    rw [list]
    exact Option.some.inj h.log.used
  have skip : u.mem.readSize .q (u.regs.rbp+8) = BitVec.ofNat 64 w.offset := by
    rw [list]
    exact Option.some.inj h.log.offset
  let t1 := op488b4500 u
  have pc0 : u.rip = plus p.entry 42 := h.pc
  have ev0 : observe u ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩ = ⟨plus p.entry 42,4,Operand.data .receive .windowsX86 p (.part 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc]
  let t2 := op488b4d10 t1
  have pc1 : t1.rip = plus p.entry 46 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ = ⟨plus p.entry 46,4,Operand.data .receive .windowsX86 p (.part 16 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc,t1,op488b4500]
  let t3 := op48034d08 t2
  have pc2 : t2.rip = plus p.entry 50 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ = ⟨plus p.entry 50,4,Operand.data .receive .windowsX86 p (.part 8 8)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,list,pc0,BitVec.add_assoc,t1,op488b4500,t2,op488b4d10]
  let t4 := op4829c8 t3
  have pc3 : t3.rip = plus p.entry 54 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ = ⟨plus p.entry 54,3,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op483d40080000 t4
  have pc4 : t4.rip = plus p.entry 57 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.bin .cmp .q (.reg .rax) (.imm 2112), 6⟩ = ⟨plus p.entry 57,6,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 63 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 42 4 (.part 0 8),cpu .receive .windowsX86 p 46 4 (.part 16 8),cpu .receive .windowsX86 p 50 4 (.part 8 8),cpu .receive .windowsX86 p 54 3 .none,cpu .receive .windowsX86 p 57 6 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 42 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rax) (.mem {base := some .rbp}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b4500_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 46 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 16}), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488b4d10_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 50 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rcx) (.mem {base := some .rbp, disp := 8}), 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op48034d08_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 54 3 (by decide) (by decide) (by decide)
      ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4829c8_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 57 6 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rax) (.imm 2112), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op483d40080000_eq t4 h.live]
    exact .nil _
  have test : Cc.b.eval t5.flags = false := by
    change Cc.b.eval (Flags.sub .q (u.mem.readSize .q (u.regs.rbp+0) - (u.mem.readSize .q (u.regs.rbp+16)+u.mem.readSize .q (u.regs.rbp+8))) (2112#64) t4.flags) = false
    rw [testB,cap,skip,used,BitVec.add_comm (BitVec.ofNat 64 (off-w.offset)),h.log.position,h.log.remaining g]
    change decide (p.extent-off < 2112) = _
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  let jump : Cpu := {t5 with rip := plus p.entry 65}
  have moved : op7277 t5 = jump := by
    unfold op7277
    rw [test,loc]
    simp [jump,plus,BitVec.add_assoc]
  have edge : Segment (engine .windows p env) p.ret t5 [cpu .receive .windowsX86 p 63 2 .none] jump := by
    have ev : observe t5 ⟨.jcc .b 119, 2⟩ = ⟨plus p.entry 63,2,[]⟩ := by simp only [observe,loc]
    refine congrStep (bodyStep (t := t5) e h.broad 63 2 (by decide) (by decide) (by decide)
      ⟨.jcc .b 119, 2⟩ (by rfl) loc h.live ?_) ev
    rw [op7277_eq t5 h.live,moved]
    exact .nil _
  have cur : u.mem.readSize .q (u.regs.rbp+16)+u.mem.readSize .q (u.regs.rbp+8) = BitVec.ofNat 64 off := by
    rw [used,skip,BitVec.add_comm,h.log.position]
  exact ⟨jump,run.append edge,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,rfl,h.ctx,h.list,h.index,h.log⟩,h.handle,fit,cur⟩⟩


end Quic.ShellUDP.Receive.X86_64.ReceiveProof
