import Proofs.QuicConnFindODCIDX86Tests

namespace Quic.ConnFindODCID.X86_64

open X86 Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (writeOutput_frame output_preserves_return allOnes carry)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {base target : Word} {m : Mem} {s u : Cpu} {b : Buffers} {i n : Nat}


theorem testCount (h : Ready base target 43 s) :
    let off := if s.regs.r8 = 0 then 192 else 52
    ∃ t, Prefix base target s (emit base [(43,3),(46,6)] []) t ∧
      Ready base target off t ∧ (∀ u i n, Inv u i n s → Inv u i n t) := by
  let d := {s.undefBit.2 with flags := Flags.logic .q s.regs.r8 s.undefBit.1 s.flags, rip := base + 46}
  have test : Prefix base target s (emit base [(43,3)] []) d := by
    refine one h (by decide) (ins43 h) rfl ?_
    simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,h.running,h.pc,BitVec.add_assoc]
  have hd : Ready base target 46 d := h.next rfl rfl rfl
  obtain ⟨jump,next⟩ := branch (after := 52) (dest := 192) hd (by decide) (by decide)
    (ins46 hd) rfl rfl
  have sel : (if Cc.eval .e d.flags then 192 else 52) = (if s.regs.r8 = 0 then 192 else 52) := by
    simp [d,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,allOnes]
  rw [sel] at next jump
  exact ⟨_,test.append jump,next,fun _ _ _ f => ⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,f.length,f.count,f.slot⟩⟩

theorem enterLoop (ok : Cursor base target u i (n+1) s) (limit : n+1 < 65536) :
    ∃ t, Prefix base target s (emit base [(43,3),(46,6)] []) t ∧
      Ready base target 52 t ∧ Inv u i (n+1) t := by
  obtain ⟨h,f⟩ := ok
  obtain ⟨t,path,ready,keep⟩ := testCount h
  have ne : s.regs.r8 ≠ 0 := by
    rw [f.count]
    intro eq
    have val := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at val
    change (n+1) % 2^64 = 0 at val
    omega
  rw [if_neg ne] at ready
  exact ⟨t,path,ready,keep _ _ _ f⟩

theorem miss (h : Ready base target 192 s) (f : Safe u s) :
    ∃ t, Prefix base target s (emit base [(192,3)] []) t ∧ Publish base target u 0 t := by
  let d := {s.undefBit.2 with regs := {s.regs with r10 := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := base + 195}
  refine ⟨d,one h (by decide) (ins192 h) rfl ?_,h.next rfl rfl rfl,⟨f.memory,f.stack,f.saved,f.env,f.output⟩,rfl⟩
  simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,h.running,h.pc,BitVec.add_assoc,Cpu.undefBit]

theorem exitEmpty (os : OS) (ok : Cursor base target u i 0 s) :
    ∃ t, Prefix base target s (emptyTrace os.profile base) t ∧ Publish base target u 0 t := by
  obtain ⟨h,f⟩ := ok
  obtain ⟨d,run,ready,keep⟩ := testCount h
  have zero : s.regs.r8 = 0 := f.count
  rw [if_pos zero] at ready
  obtain ⟨t,tail,res⟩ := miss ready (keep _ _ _ f).toSafe
  refine ⟨t,?_,res⟩
  cases os <;> exact run.append tail

theorem foundSlot (h : Ready base target 166 s) (f : Inv u i n s) :
    ∃ t, Prefix base target s (emit base [(166,3),(169,2)] []) t ∧
      Publish base target u (BitVec.ofNat 64 (ConnAt.slotOffset ConnAt.tableOffset i)) t := by
  let d := {s with regs := {s.regs with r10 := s.regs.r10 - s.regs.rcx}, flags := Flags.sub .q s.regs.r10 s.regs.rcx s.flags, rip := base + 169}
  have sub : Prefix base target s (emit base [(166,3)] []) d := by
    refine one h (by decide) (ins166 h) rfl ?_
    simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,h.running,h.pc,BitVec.add_assoc,Flags.subResult]
  have hd : Ready base target 169 d := h.next rfl rfl rfl
  let t := {d with rip := base + 195}
  have jump : Prefix base target d (emit base [(169,2)] []) t := by
    refine one hd (by decide) (ins169 hd) rfl ?_
    have canon : canonical (base + 195#64) = true := h.code 195 (by decide)
    simp [t,step,Cpu.stopped,hd.running,Op.lockIllegal,Cpu.setRipChecked,hd.pc,BitVec.add_assoc,canon]
  refine ⟨t,sub.append jump,h.next rfl rfl rfl,⟨f.memory,f.stack,f.saved,f.env,f.output⟩,?_⟩
  change s.regs.r10 - s.regs.rcx = _
  rw [f.slot,f.node]; exact offsetFromBase _ _

theorem bump (h : Ready base target 171 s) (f : Inv u i (n+1) s) :
    ∃ t, Prefix base target s (emit base [(171,7),(178,3),(181,5)] []) t ∧
      Cursor base target u (i+1) n t := by
  let a := {s with regs := {s.regs with r10 := s.regs.r10 + 2520}, flags := Flags.add .q s.regs.r10 2520 s.flags, rip := base+178}
  have inc : Prefix base target s (emit base [(171,7)] []) a := by
    refine one h (by decide) (ins171 h) rfl ?_
    simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,a,h.running,h.pc,BitVec.add_assoc,Flags.addResult]
  have ha : Ready base target 178 a := h.next rfl rfl rfl
  let d := {a with regs := {a.regs with r8 := a.regs.r8 - 1}, flags := Flags.dec .q a.regs.r8 a.flags, rip := base+181}
  have dec : Prefix base target a (emit base [(178,3)] []) d := by
    refine one ha (by decide) (ins178 ha) rfl ?_
    simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,ha.running,ha.pc,BitVec.add_assoc,Flags.subResult]
  have hd : Ready base target 181 d := h.next rfl rfl rfl
  let t := {d with rip := base + 43}
  have jump : Prefix base target d (emit base [(181,5)] []) t := by
    refine one hd (by decide) (ins181 hd) rfl ?_
    have canon : canonical (base + 43#64) = true := h.code 43 (by decide)
    simp [t,step,Cpu.stopped,hd.running,Op.lockIllegal,Cpu.setRipChecked,hd.pc,BitVec.add_assoc,canon]
  refine ⟨t,inc.append (dec.append jump),h.next rfl rfl rfl,
    ⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,f.socket,f.address,f.node,f.length,?_,?_⟩⟩
  · change s.regs.r8 - 1 = _
    rw [f.count,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · change s.regs.r10 + 2520 = _
    rw [f.slot,nextSlot]

end Quic.ConnFindODCID.X86_64
