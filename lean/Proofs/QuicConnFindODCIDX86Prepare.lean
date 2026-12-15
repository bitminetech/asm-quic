import Proofs.QuicConnFindODCIDX86Cycle

namespace Quic.ConnFindODCID.X86_64

open X86 Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (writeOutput_frame output_preserves_return allOnes carry)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {base target : Word} {m : Mem} {s u : Cpu} {b : Buffers} {i n : Nat}

theorem cmpAbove (a b : Word) (old : Flags) :
    Cc.eval .a (Flags.sub .q a b old) = decide (b.toNat < a.toNat) := by
  change (!(Flags.sub .q a b old).cf && !(Flags.sub .q a b old).zf) = _
  rw [carry, qwordZero, show (a == b) = decide (a = b) by apply Bool.eq_iff_iff.mpr; simp]
  by_cases same : a = b
  · subst b
    simp
  · have unequal : a.toNat ≠ b.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    by_cases below : a.toNat < b.toNat
    · simp [below, show ¬b.toNat < a.toNat by omega]
    · simp [below, same, show b.toNat < a.toNat by omega]


theorem capacity (h : Ready base target 0 s) :
    ∃ t, Prefix base target s (emit base [(0,4),(4,6)] [⟨.read,s.regs.r8,8⟩]) t ∧
      Ready base target (if reader.capacity s.mem (buffers s) < 32 then 186 else 10) t ∧
      t.mem = s.mem ∧ t.regs = s.regs ∧ ambient t = ambient s := by
  let d := {s with flags := Flags.sub .q (s.mem.readSize .q s.regs.r8) 32 s.flags, rip := base + 4}
  have cmp : Prefix base target s (emit base [(0,4)] [⟨.read,s.regs.r8,8⟩]) d := by
    refine one h (by decide) (ins0 h) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,h.running,h.pc,BitVec.add_assoc]
  have h4 : Ready base target 4 d := h.next rfl rfl rfl

  obtain ⟨jump,next⟩ := branch (after := 10) (dest := 186) h4 (by decide) (by decide)
    (ins4 h4) rfl rfl
  have size : (s.mem.readSize .q s.regs.r8).toNat = reader.capacity s.mem (buffers s) :=
    (readNat _ _ 8 (by decide)).1.symm
  have eq : (if Cc.eval .b d.flags then 186 else 10) =
      (if reader.capacity s.mem (buffers s) < 32 then 186 else 10) := by
    change (if (Flags.sub .q (s.mem.readSize .q s.regs.r8) 32 s.flags).cf then _ else _) = _
    rw [carry,size]; simp
  rw [← eq]
  exact ⟨_,cmp.append jump,next,rfl,rfl,rfl⟩

structure Inputs (u s : Cpu) : Prop extends Safe u s where
  cid : s.regs.rdi = u.regs.rdi
  socket : s.regs.rsi = u.regs.rsi
  address : s.regs.rdx = u.regs.rdx
  node : s.regs.rcx = u.regs.rcx
  length : s.regs.rax = u.mem.readSize .q u.regs.rdi

def guardTrace (base : Word) (b : Buffers) :=
  emit base [(0,4),(4,6),(10,3),(13,4),(17,6)] [⟨.read,b.capacity,8⟩,⟨.read,b.cid,8⟩]

theorem checkSize (h : Ready base target 0 u)
    (room : 32 ≤ reader.capacity u.mem (buffers u)) :
    ∃ t, Prefix base target u (guardTrace base (buffers u)) t ∧
      Ready base target (if 20 < (reader.cid u.mem (buffers u).cid).size then 192 else 23) t ∧
      Inputs u t := by
  obtain ⟨s,pre,h10,mem,regs,env⟩ := capacity h
  rw [if_neg (Nat.not_lt.mpr room)] at h10
  let a := {s with regs := {s.regs with rax := s.mem.readSize .q s.regs.rdi}, rip := base + 13}
  have load : Prefix base target s (emit base [(10,3)] [⟨.read,s.regs.rdi,8⟩]) a := by
    refine one h10 (by decide) (ins10 h10) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,a,h10.running,h10.pc,BitVec.add_assoc]
  have h13 : Ready base target 13 a := h10.next rfl rfl rfl
  let d := {a with flags := Flags.sub .q a.regs.rax 20 a.flags, rip := base + 17}
  have cmp : Prefix base target a (emit base [(13,4)] []) d := by
    refine one h13 (by decide) (ins13 h13) rfl ?_
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,h13.running,h13.pc,BitVec.add_assoc]
  have h17 : Ready base target 17 d := h13.next rfl rfl rfl

  obtain ⟨jump,next⟩ := branch (after := 23) (dest := 192) h17 (by decide) (by decide)
    (ins17 h17) rfl rfl
  have val : a.regs.rax = u.mem.readSize .q u.regs.rdi := by simp [a,regs,mem]
  have len : a.regs.rax.toNat = (reader.cid u.mem (buffers u).cid).size := by
    rw [val]; exact (readNat _ _ 8 (by decide)).1.symm
  have eq : (if Cc.eval .a d.flags then 192 else 23) =
      (if 20 < (reader.cid u.mem (buffers u).cid).size then 192 else 23) := by
    change (if Cc.eval .a (Flags.sub .q a.regs.rax 20 a.flags) then _ else _) = _
    rw [cmpAbove,len]; simp
  rw [← eq]
  rw [regs] at load
  refine ⟨_,pre.append (load.append (cmp.append jump)),next,
    ⟨⟨mem,?_,?_,env,?_⟩,?_,?_,?_,?_,val⟩⟩ <;>
    simp [a,d,Cpu.setRip,nonvolatile,regs]

def headerTrace (base : Word) (b : Buffers) :=
  emit base [(23,7),(30,7),(37,3),(40,3)]
    [⟨.read,b.node+920,8⟩,⟨.read,b.node+912,8⟩,⟨.read,b.socket,8⟩]

theorem readTable (h : Ready base target 23 s) (f : Inputs u s)
    (table : reader.table u.mem (buffers u) = ConnAt.tableOffset) :
    ∃ t, Prefix base target s (headerTrace base (buffers u)) t ∧
      Cursor base target u 0 (reader.count u.mem (buffers u)) t := by
  let a := {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rcx + 920)}, rip := base + 30}
  have t23 : Prefix base target s (emit base [(23,7)] [⟨.read,s.regs.rcx + 920,8⟩]) a := by
    refine one h (by decide) (ins23 h) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,a,h.running,h.pc,BitVec.add_assoc]
  have h30 : Ready base target 30 a := h.next rfl rfl rfl
  let d := {a with regs := {a.regs with r10 := a.mem.readSize .q (a.regs.rcx + 912)}, rip := base + 37}
  have t30 : Prefix base target a (emit base [(30,7)] [⟨.read,a.regs.rcx + 912,8⟩]) d := by
    refine one h30 (by decide) (ins30 h30) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,d,h30.running,h30.pc,BitVec.add_assoc]
  have h37 : Ready base target 37 d := h30.next rfl rfl rfl
  let q := {d with regs := {d.regs with r10 := d.regs.r10 + d.regs.rcx}, flags := Flags.add .q d.regs.r10 d.regs.rcx d.flags, rip := base + 40}
  have t37 : Prefix base target d (emit base [(37,3)] []) q := by
    refine one h37 (by decide) (ins37 h37) rfl ?_
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,q,h37.running,h37.pc,BitVec.add_assoc,Flags.addResult]
  have h40 : Ready base target 40 q := h37.next rfl rfl rfl
  let t := {q with regs := {q.regs with rsi := q.mem.readSize .q q.regs.rsi}, rip := base + 43}
  have t40 : Prefix base target q (emit base [(40,3)] [⟨.read,q.regs.rsi,8⟩]) t := by
    refine one h40 (by decide) (ins40 h40) ?_ ?_
    · simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    · simp [step,Cpu.stopped,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Ea.addr,Ea.offset,Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,t,h40.running,h40.pc,BitVec.add_assoc]
  have h43 : Ready base target 43 t := h40.next rfl rfl rfl

  rw [f.node] at t23
  rw [show a.regs.rcx = u.regs.rcx from f.node] at t30
  rw [show q.regs.rsi = u.regs.rsi from f.socket] at t40
  refine ⟨t,t23.append (t30.append (t37.append t40)),h43,
    ⟨⟨f.memory,f.stack,f.saved,f.env,f.output⟩,f.cid,?_,f.address,f.node,f.length,?_,?_⟩⟩
  · change s.mem.readSize .q s.regs.rsi = _
    rw [f.memory,f.socket]
  · change s.mem.readSize .q (s.regs.rcx + 920) = _
    rw [f.memory,f.node]; exact (wordRead _ _).symm
  · change s.mem.readSize .q (s.regs.rcx + 912) + s.regs.rcx = _
    rw [f.memory,f.node,BitVec.add_comm,← wordRead]
    change _ + BitVec.ofNat 64 (reader.table u.mem (buffers u)) = _
    rw [table]; rfl

end Quic.ConnFindODCID.X86_64
