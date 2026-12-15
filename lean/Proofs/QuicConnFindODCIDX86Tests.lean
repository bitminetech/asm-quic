import Proofs.QuicConnFindODCIDX86Decode

namespace Quic.ConnFindODCID.X86_64

open X86 Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (writeOutput_frame output_preserves_return allOnes carry)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 450000

variable {base target : Word} {m : Mem} {s u : Cpu} {b : Buffers} {i n : Nat}

theorem test0 (h : Ready base target 52 s) (f : Inv u i n s) :
    ∃ t, Prefix base target s (emit base [(52,5), (57,2)]
      [⟨.read,(slotAddress (buffers u) ConnAt.tableOffset i) + 4,4⟩]) t ∧
      Ready base target (if (u.mem.readSize .d (slotAddress (buffers u) ConnAt.tableOffset i + 4)).setWidth 32 = 0 then 171 else 59) t ∧ Inv u i n t := by
  let a := s
  have ha := h
  let d := {a with flags := Flags.sub .d (s.mem.readSize .d (s.regs.r10 + 4)) 0 s.flags, rip := base + 57}
  have cmp : Prefix base target a (emit base [(52,5)]
      [⟨.read,(s.regs.r10 + 4),4⟩]) d := by
    refine one ha (by decide) (ins52 ha) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,a]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,a,h.running,h.pc,BitVec.add_assoc]
  have hd : Ready base target 57 d := h.next rfl rfl rfl
  obtain ⟨take,next⟩ := branch (after := 59) (dest := 171) hd (by decide) (by decide)
    (ins57 hd) rfl rfl
  have cond : (if Cc.eval .e d.flags then 171 else 59) =
      (if (u.mem.readSize .d (slotAddress (buffers u) ConnAt.tableOffset i + 4)).setWidth 32 = 0 then 171 else 59) := by
    simp [d,a,Cc.eval,qwordZero,zero32,f.slot,f.memory,f.socket,f.length,f.cid,f.address,
      buffers,ite_not,ne_eq]
    all_goals
      split <;> rename_i eq
      · rw [if_pos eq.symm]
      · rw [if_neg (Ne.symm eq)]
  rw [← cond]
  refine ⟨_,?_,next,⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,
    f.length,f.count,f.slot⟩⟩
  have path := cmp.append (take)
  simpa only [buffers,f.slot,f.cid,f.address] using path

theorem test1 (h : Ready base target 59 s) (f : Inv u i n s) :
    ∃ t, Prefix base target s (emit base [(59,5), (64,2)]
      [⟨.read,(slotAddress (buffers u) ConnAt.tableOffset i) + 16,8⟩]) t ∧
      Ready base target (if u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 16) = 0 then 171 else 66) t ∧ Inv u i n t := by
  let a := s
  have ha := h
  let d := {a with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r10 + 16)) 0 s.flags, rip := base + 64}
  have cmp : Prefix base target a (emit base [(59,5)]
      [⟨.read,(s.regs.r10 + 16),8⟩]) d := by
    refine one ha (by decide) (ins59 ha) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,a]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,a,h.running,h.pc,BitVec.add_assoc]
  have hd : Ready base target 64 d := h.next rfl rfl rfl
  obtain ⟨take,next⟩ := branch (after := 66) (dest := 171) hd (by decide) (by decide)
    (ins64 hd) rfl rfl
  have cond : (if Cc.eval .e d.flags then 171 else 66) =
      (if u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 16) = 0 then 171 else 66) := by
    simp [d,a,Cc.eval,qwordZero,zero32,f.slot,f.memory,f.socket,f.length,f.cid,f.address,
      buffers,ite_not,ne_eq]
    all_goals
      split <;> rename_i eq
      · rw [if_pos eq.symm]
      · rw [if_neg (Ne.symm eq)]
  rw [← cond]
  refine ⟨_,?_,next,⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,
    f.length,f.count,f.slot⟩⟩
  have path := cmp.append (take)
  simpa only [buffers,f.slot,f.cid,f.address] using path

theorem test2 (h : Ready base target 66 s) (f : Inv u i n s) :
    ∃ t, Prefix base target s (emit base [(66,5), (71,2)]
      [⟨.read,(slotAddress (buffers u) ConnAt.tableOffset i) + 8,8⟩]) t ∧
      Ready base target (if u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 8) ≠ 1 then 171 else 73) t ∧ Inv u i n t := by
  let a := s
  have ha := h
  let d := {a with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r10 + 8)) 1 s.flags, rip := base + 71}
  have cmp : Prefix base target a (emit base [(66,5)]
      [⟨.read,(s.regs.r10 + 8),8⟩]) d := by
    refine one ha (by decide) (ins66 ha) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,a]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,a,h.running,h.pc,BitVec.add_assoc]
  have hd : Ready base target 71 d := h.next rfl rfl rfl
  obtain ⟨take,next⟩ := branch (after := 73) (dest := 171) hd (by decide) (by decide)
    (ins71 hd) rfl rfl
  have cond : (if Cc.eval .ne d.flags then 171 else 73) =
      (if u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 8) ≠ 1 then 171 else 73) := by
    simp [d,a,Cc.eval,qwordZero,zero32,f.slot,f.memory,f.socket,f.length,f.cid,f.address,
      buffers,ite_not,ne_eq]
    all_goals
      split <;> rename_i eq
      · rw [if_pos eq.symm]
      · rw [if_neg (Ne.symm eq)]
  rw [← cond]
  refine ⟨_,?_,next,⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,
    f.length,f.count,f.slot⟩⟩
  have path := cmp.append (take)
  simpa only [buffers,f.slot,f.cid,f.address] using path

theorem test3 (h : Ready base target 73 s) (f : Inv u i n s) :
    ∃ t, Prefix base target s (emit base [(73,4), (77,2)]
      [⟨.read,(slotAddress (buffers u) ConnAt.tableOffset i) + 32,8⟩]) t ∧
      Ready base target (if u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 32) ≠ u.mem.readSize .q (buffers u).socket then 171 else 79) t ∧ Inv u i n t := by
  let a := s
  have ha := h
  let d := {a with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r10 + 32)) s.regs.rsi s.flags, rip := base + 77}
  have cmp : Prefix base target a (emit base [(73,4)]
      [⟨.read,(s.regs.r10 + 32),8⟩]) d := by
    refine one ha (by decide) (ins73 ha) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,a]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,a,h.running,h.pc,BitVec.add_assoc]
  have hd : Ready base target 77 d := h.next rfl rfl rfl
  obtain ⟨take,next⟩ := branch (after := 79) (dest := 171) hd (by decide) (by decide)
    (ins77 hd) rfl rfl
  have cond : (if Cc.eval .ne d.flags then 171 else 79) =
      (if u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 32) ≠ u.mem.readSize .q (buffers u).socket then 171 else 79) := by
    simp [d,a,Cc.eval,qwordZero,zero32,f.slot,f.memory,f.socket,f.length,f.cid,f.address,
      buffers,ite_not,ne_eq]
    all_goals
      split <;> rename_i eq
      · rw [if_pos eq.symm]
      · rw [if_neg (Ne.symm eq)]
  rw [← cond]
  refine ⟨_,?_,next,⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,
    f.length,f.count,f.slot⟩⟩
  have path := cmp.append (take)
  simpa only [buffers,f.slot,f.cid,f.address] using path

theorem test4 (h : Ready base target 79 s) (f : Inv u i n s) :
    ∃ t, Prefix base target s (emit base [(79,7), (86,2)]
      [⟨.read,(slotAddress (buffers u) ConnAt.tableOffset i) + 232,8⟩]) t ∧
      Ready base target (if u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 232) ≠ u.mem.readSize .q (buffers u).cid then 171 else 88) t ∧ Inv u i n t := by
  let a := s
  have ha := h
  let d := {a with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r10 + 232)) s.regs.rax s.flags, rip := base + 86}
  have cmp : Prefix base target a (emit base [(79,7)]
      [⟨.read,(s.regs.r10 + 232),8⟩]) d := by
    refine one ha (by decide) (ins79 ha) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,a]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,a,h.running,h.pc,BitVec.add_assoc]
  have hd : Ready base target 86 d := h.next rfl rfl rfl
  obtain ⟨take,next⟩ := branch (after := 88) (dest := 171) hd (by decide) (by decide)
    (ins86 hd) rfl rfl
  have cond : (if Cc.eval .ne d.flags then 171 else 88) =
      (if u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 232) ≠ u.mem.readSize .q (buffers u).cid then 171 else 88) := by
    simp [d,a,Cc.eval,qwordZero,zero32,f.slot,f.memory,f.socket,f.length,f.cid,f.address,
      buffers,ite_not,ne_eq]
    all_goals
      split <;> rename_i eq
      · rw [if_pos eq.symm]
      · rw [if_neg (Ne.symm eq)]
  rw [← cond]
  refine ⟨_,?_,next,⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,
    f.length,f.count,f.slot⟩⟩
  have path := cmp.append (take)
  simpa only [buffers,f.slot,f.cid,f.address] using path

theorem test5 (h : Ready base target 88 s) (f : Inv u i n s) :
    ∃ t, Prefix base target s (emit base [(88,4), (92,7), (99,2)]
      [⟨.read,((buffers u).cid + 8),8⟩,⟨.read,(slotAddress (buffers u) ConnAt.tableOffset i) + 240,8⟩]) t ∧
      Ready base target (if u.mem.readSize .q ((buffers u).cid + 8) ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 240) then 171 else 101) t ∧ Inv u i n t := by
  let a := {s with regs := {s.regs with r11 := s.mem.readSize .q (s.regs.rdi + 8)}, rip := base + 92}
  have load : Prefix base target s (emit base [(88,4)] [⟨.read,(s.regs.rdi + 8),8⟩]) a := by
    refine one h (by decide) (ins88 h) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,h.running,h.pc,BitVec.add_assoc,a]
  have ha : Ready base target 92 a := h.next rfl rfl rfl
  let d := {a with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r10 + 240)) a.regs.r11 s.flags, rip := base + 99}
  have cmp : Prefix base target a (emit base [(92,7)]
      [⟨.read,(s.regs.r10 + 240),8⟩]) d := by
    refine one ha (by decide) (ins92 ha) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,a]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,a,h.running,h.pc,BitVec.add_assoc]
  have hd : Ready base target 99 d := h.next rfl rfl rfl
  obtain ⟨take,next⟩ := branch (after := 101) (dest := 171) hd (by decide) (by decide)
    (ins99 hd) rfl rfl
  have cond : (if Cc.eval .ne d.flags then 171 else 101) =
      (if u.mem.readSize .q ((buffers u).cid + 8) ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 240) then 171 else 101) := by
    simp [d,a,Cc.eval,qwordZero,zero32,f.slot,f.memory,f.socket,f.length,f.cid,f.address,
      buffers,ite_not,ne_eq]
    all_goals
      split <;> rename_i eq
      · rw [if_pos eq.symm]
      · rw [if_neg (Ne.symm eq)]
  rw [← cond]
  refine ⟨_,?_,next,⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,
    f.length,f.count,f.slot⟩⟩
  have path := load.append (cmp.append (take))
  simpa only [buffers,f.slot,f.cid,f.address] using path

theorem test6 (h : Ready base target 101 s) (f : Inv u i n s) :
    ∃ t, Prefix base target s (emit base [(101,4), (105,7), (112,2)]
      [⟨.read,((buffers u).cid + 16),8⟩,⟨.read,(slotAddress (buffers u) ConnAt.tableOffset i) + 248,8⟩]) t ∧
      Ready base target (if u.mem.readSize .q ((buffers u).cid + 16) ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 248) then 171 else 114) t ∧ Inv u i n t := by
  let a := {s with regs := {s.regs with r11 := s.mem.readSize .q (s.regs.rdi + 16)}, rip := base + 105}
  have load : Prefix base target s (emit base [(101,4)] [⟨.read,(s.regs.rdi + 16),8⟩]) a := by
    refine one h (by decide) (ins101 h) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,h.running,h.pc,BitVec.add_assoc,a]
  have ha : Ready base target 105 a := h.next rfl rfl rfl
  let d := {a with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r10 + 248)) a.regs.r11 s.flags, rip := base + 112}
  have cmp : Prefix base target a (emit base [(105,7)]
      [⟨.read,(s.regs.r10 + 248),8⟩]) d := by
    refine one ha (by decide) (ins105 ha) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,a]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,a,h.running,h.pc,BitVec.add_assoc]
  have hd : Ready base target 112 d := h.next rfl rfl rfl
  obtain ⟨take,next⟩ := branch (after := 114) (dest := 171) hd (by decide) (by decide)
    (ins112 hd) rfl rfl
  have cond : (if Cc.eval .ne d.flags then 171 else 114) =
      (if u.mem.readSize .q ((buffers u).cid + 16) ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 248) then 171 else 114) := by
    simp [d,a,Cc.eval,qwordZero,zero32,f.slot,f.memory,f.socket,f.length,f.cid,f.address,
      buffers,ite_not,ne_eq]
    all_goals
      split <;> rename_i eq
      · rw [if_pos eq.symm]
      · rw [if_neg (Ne.symm eq)]
  rw [← cond]
  refine ⟨_,?_,next,⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,
    f.length,f.count,f.slot⟩⟩
  have path := load.append (cmp.append (take))
  simpa only [buffers,f.slot,f.cid,f.address] using path

theorem test7 (h : Ready base target 114 s) (f : Inv u i n s) :
    ∃ t, Prefix base target s (emit base [(114,4), (118,7), (125,2)]
      [⟨.read,((buffers u).cid + 24),8⟩,⟨.read,(slotAddress (buffers u) ConnAt.tableOffset i) + 256,8⟩]) t ∧
      Ready base target (if u.mem.readSize .q ((buffers u).cid + 24) ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 256) then 171 else 127) t ∧ Inv u i n t := by
  let a := {s with regs := {s.regs with r11 := s.mem.readSize .q (s.regs.rdi + 24)}, rip := base + 118}
  have load : Prefix base target s (emit base [(114,4)] [⟨.read,(s.regs.rdi + 24),8⟩]) a := by
    refine one h (by decide) (ins114 h) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,h.running,h.pc,BitVec.add_assoc,a]
  have ha : Ready base target 118 a := h.next rfl rfl rfl
  let d := {a with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r10 + 256)) a.regs.r11 s.flags, rip := base + 125}
  have cmp : Prefix base target a (emit base [(118,7)]
      [⟨.read,(s.regs.r10 + 256),8⟩]) d := by
    refine one ha (by decide) (ins118 ha) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,a]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,a,h.running,h.pc,BitVec.add_assoc]
  have hd : Ready base target 125 d := h.next rfl rfl rfl
  obtain ⟨take,next⟩ := branch (after := 127) (dest := 171) hd (by decide) (by decide)
    (ins125 hd) rfl rfl
  have cond : (if Cc.eval .ne d.flags then 171 else 127) =
      (if u.mem.readSize .q ((buffers u).cid + 24) ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 256) then 171 else 127) := by
    simp [d,a,Cc.eval,qwordZero,zero32,f.slot,f.memory,f.socket,f.length,f.cid,f.address,
      buffers,ite_not,ne_eq]
    all_goals
      split <;> rename_i eq
      · rw [if_pos eq.symm]
      · rw [if_neg (Ne.symm eq)]
  rw [← cond]
  refine ⟨_,?_,next,⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,
    f.length,f.count,f.slot⟩⟩
  have path := load.append (cmp.append (take))
  simpa only [buffers,f.slot,f.cid,f.address] using path

theorem test8 (h : Ready base target 127 s) (f : Inv u i n s) :
    ∃ t, Prefix base target s (emit base [(127,3), (130,4), (134,2)]
      [⟨.read,(buffers u).address,8⟩,⟨.read,(slotAddress (buffers u) ConnAt.tableOffset i) + 40,8⟩]) t ∧
      Ready base target (if u.mem.readSize .q (buffers u).address ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 40) then 171 else 136) t ∧ Inv u i n t := by
  let a := {s with regs := {s.regs with r11 := s.mem.readSize .q s.regs.rdx}, rip := base + 130}
  have load : Prefix base target s (emit base [(127,3)] [⟨.read,s.regs.rdx,8⟩]) a := by
    refine one h (by decide) (ins127 h) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,h.running,h.pc,BitVec.add_assoc,a]
  have ha : Ready base target 130 a := h.next rfl rfl rfl
  let d := {a with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r10 + 40)) a.regs.r11 s.flags, rip := base + 134}
  have cmp : Prefix base target a (emit base [(130,4)]
      [⟨.read,(s.regs.r10 + 40),8⟩]) d := by
    refine one ha (by decide) (ins130 ha) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,a]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,a,h.running,h.pc,BitVec.add_assoc]
  have hd : Ready base target 134 d := h.next rfl rfl rfl
  obtain ⟨take,next⟩ := branch (after := 136) (dest := 171) hd (by decide) (by decide)
    (ins134 hd) rfl rfl
  have cond : (if Cc.eval .ne d.flags then 171 else 136) =
      (if u.mem.readSize .q (buffers u).address ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 40) then 171 else 136) := by
    simp [d,a,Cc.eval,qwordZero,zero32,f.slot,f.memory,f.socket,f.length,f.cid,f.address,
      buffers,ite_not,ne_eq]
    all_goals
      split <;> rename_i eq
      · rw [if_pos eq.symm]
      · rw [if_neg (Ne.symm eq)]
  rw [← cond]
  refine ⟨_,?_,next,⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,
    f.length,f.count,f.slot⟩⟩
  have path := load.append (cmp.append (take))
  simpa only [buffers,f.slot,f.cid,f.address] using path

theorem test9 (h : Ready base target 136 s) (f : Inv u i n s) :
    ∃ t, Prefix base target s (emit base [(136,4), (140,4), (144,2)]
      [⟨.read,((buffers u).address + 8),8⟩,⟨.read,(slotAddress (buffers u) ConnAt.tableOffset i) + 48,8⟩]) t ∧
      Ready base target (if u.mem.readSize .q ((buffers u).address + 8) ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 48) then 171 else 146) t ∧ Inv u i n t := by
  let a := {s with regs := {s.regs with r11 := s.mem.readSize .q (s.regs.rdx + 8)}, rip := base + 140}
  have load : Prefix base target s (emit base [(136,4)] [⟨.read,(s.regs.rdx + 8),8⟩]) a := by
    refine one h (by decide) (ins136 h) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,h.running,h.pc,BitVec.add_assoc,a]
  have ha : Ready base target 140 a := h.next rfl rfl rfl
  let d := {a with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r10 + 48)) a.regs.r11 s.flags, rip := base + 144}
  have cmp : Prefix base target a (emit base [(140,4)]
      [⟨.read,(s.regs.r10 + 48),8⟩]) d := by
    refine one ha (by decide) (ins140 ha) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,a]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,a,h.running,h.pc,BitVec.add_assoc]
  have hd : Ready base target 144 d := h.next rfl rfl rfl
  obtain ⟨take,next⟩ := branch (after := 146) (dest := 171) hd (by decide) (by decide)
    (ins144 hd) rfl rfl
  have cond : (if Cc.eval .ne d.flags then 171 else 146) =
      (if u.mem.readSize .q ((buffers u).address + 8) ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 48) then 171 else 146) := by
    simp [d,a,Cc.eval,qwordZero,zero32,f.slot,f.memory,f.socket,f.length,f.cid,f.address,
      buffers,ite_not,ne_eq]
    all_goals
      split <;> rename_i eq
      · rw [if_pos eq.symm]
      · rw [if_neg (Ne.symm eq)]
  rw [← cond]
  refine ⟨_,?_,next,⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,
    f.length,f.count,f.slot⟩⟩
  have path := load.append (cmp.append (take))
  simpa only [buffers,f.slot,f.cid,f.address] using path

theorem test10 (h : Ready base target 146 s) (f : Inv u i n s) :
    ∃ t, Prefix base target s (emit base [(146,4), (150,4), (154,2)]
      [⟨.read,((buffers u).address + 16),8⟩,⟨.read,(slotAddress (buffers u) ConnAt.tableOffset i) + 56,8⟩]) t ∧
      Ready base target (if u.mem.readSize .q ((buffers u).address + 16) ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 56) then 171 else 156) t ∧ Inv u i n t := by
  let a := {s with regs := {s.regs with r11 := s.mem.readSize .q (s.regs.rdx + 16)}, rip := base + 150}
  have load : Prefix base target s (emit base [(146,4)] [⟨.read,(s.regs.rdx + 16),8⟩]) a := by
    refine one h (by decide) (ins146 h) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,h.running,h.pc,BitVec.add_assoc,a]
  have ha : Ready base target 150 a := h.next rfl rfl rfl
  let d := {a with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r10 + 56)) a.regs.r11 s.flags, rip := base + 154}
  have cmp : Prefix base target a (emit base [(150,4)]
      [⟨.read,(s.regs.r10 + 56),8⟩]) d := by
    refine one ha (by decide) (ins150 ha) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,a]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,a,h.running,h.pc,BitVec.add_assoc]
  have hd : Ready base target 154 d := h.next rfl rfl rfl
  obtain ⟨take,next⟩ := branch (after := 156) (dest := 171) hd (by decide) (by decide)
    (ins154 hd) rfl rfl
  have cond : (if Cc.eval .ne d.flags then 171 else 156) =
      (if u.mem.readSize .q ((buffers u).address + 16) ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 56) then 171 else 156) := by
    simp [d,a,Cc.eval,qwordZero,zero32,f.slot,f.memory,f.socket,f.length,f.cid,f.address,
      buffers,ite_not,ne_eq]
    all_goals
      split <;> rename_i eq
      · rw [if_pos eq.symm]
      · rw [if_neg (Ne.symm eq)]
  rw [← cond]
  refine ⟨_,?_,next,⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,
    f.length,f.count,f.slot⟩⟩
  have path := load.append (cmp.append (take))
  simpa only [buffers,f.slot,f.cid,f.address] using path

theorem test11 (h : Ready base target 156 s) (f : Inv u i n s) :
    ∃ t, Prefix base target s (emit base [(156,4), (160,4), (164,2)]
      [⟨.read,((buffers u).address + 24),8⟩,⟨.read,(slotAddress (buffers u) ConnAt.tableOffset i) + 64,8⟩]) t ∧
      Ready base target (if u.mem.readSize .q ((buffers u).address + 24) ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 64) then 171 else 166) t ∧ Inv u i n t := by
  let a := {s with regs := {s.regs with r11 := s.mem.readSize .q (s.regs.rdx + 24)}, rip := base + 160}
  have load : Prefix base target s (emit base [(156,4)] [⟨.read,(s.regs.rdx + 24),8⟩]) a := by
    refine one h (by decide) (ins156 h) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,h.running,h.pc,BitVec.add_assoc,a]
  have ha : Ready base target 160 a := h.next rfl rfl rfl
  let d := {a with flags := Flags.sub .q (s.mem.readSize .q (s.regs.r10 + 64)) a.regs.r11 s.flags, rip := base + 164}
  have cmp : Prefix base target a (emit base [(160,4)]
      [⟨.read,(s.regs.r10 + 64),8⟩]) d := by
    refine one ha (by decide) (ins160 ha) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,a]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,a,h.running,h.pc,BitVec.add_assoc]
  have hd : Ready base target 164 d := h.next rfl rfl rfl
  obtain ⟨take,next⟩ := branch (after := 166) (dest := 171) hd (by decide) (by decide)
    (ins164 hd) rfl rfl
  have cond : (if Cc.eval .ne d.flags then 171 else 166) =
      (if u.mem.readSize .q ((buffers u).address + 24) ≠ u.mem.readSize .q (slotAddress (buffers u) ConnAt.tableOffset i + 64) then 171 else 166) := by
    simp [d,a,Cc.eval,qwordZero,zero32,f.slot,f.memory,f.socket,f.length,f.cid,f.address,
      buffers,ite_not,ne_eq]
    all_goals
      split <;> rename_i eq
      · rw [if_pos eq.symm]
      · rw [if_neg (Ne.symm eq)]
  rw [← cond]
  refine ⟨_,?_,next,⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,
    f.length,f.count,f.slot⟩⟩
  have path := load.append (cmp.append (take))
  simpa only [buffers,f.slot,f.cid,f.address] using path


end Quic.ConnFindODCID.X86_64
