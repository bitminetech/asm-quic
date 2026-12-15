import Proofs.QuicV2X86_64Fetch

namespace Quic.V2.X86_64
open X86
open Quic.Vget (TraceEvent Apart relativeAddress wireBytes)
open Quic.Vget.X86_64 (OS ambient)
open Registered (Public)

set_option maxHeartbeats 5800000
set_option maxRecDepth 9600
set_option linter.unusedSimpArgs false

def logic (s : Cpu) (sz : Size) (x : Val) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic sz x s.undefBit.1 s.flags}

def scalar (b : Val) (s : Cpu) (i : Nat) : Cpu :=
  let dst := atOffset b offsets[i+1]!
  let next := fun (t : Cpu) => {t with rip := dst}
  let write := fun (r : GPR) v => next {s with regs := s.regs.set r v}
  let push := fun (v : Val) (rip : Val) => {s with rip := rip, regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) v}
  let pop := fun r => next {s with regs := ({s.regs with rsp := s.regs.rsp+8} : Regs).set r (s.mem.readSize .q s.regs.rsp)}
  let compare := fun x y => next {s with flags := Flags.sub .q x y s.flags}
  let jump := fun (c : Cc) off =>
    {s with rip := if c.eval s.flags then atOffset b off else dst}
  let store := fun p v => next {s with mem := s.mem.writeSize .q p v}
  let add := fun (r : GPR) (x y : Val) =>
    next {s with regs := s.regs.set r (x+y),flags := Flags.add .q x y s.flags}
  let sub := fun (r : GPR) (x y : Val) =>
    next {s with regs := s.regs.set r (x-y),flags := Flags.sub .q x y s.flags}
  let load := fun r off => write r (s.mem.readSize .q (s.regs.rsp+off))
  let xor := fun r => next {(logic s .d 0) with regs := s.regs.set r 0}
  match i with
  | 0 => push s.regs.rbx dst
  | 1 => push s.regs.rbp dst
  | 2 => push s.regs.r12 dst
  | 3 => push s.regs.r13 dst
  | 4 => push s.regs.r14 dst
  | 5 => push s.regs.r15 dst
  | 6 => sub .rsp s.regs.rsp 88
  | 7 => write .rbx s.regs.rdi
  | 8 => write .rbp (s.mem.readSize .q s.regs.rsi)
  | 9 => add .rbp s.regs.rbp s.regs.rbx
  | 10 => write .r12 s.regs.rdx
  | 11 | 37 => write .rdx (s.regs.rsp+48)
  | 12 | 38 => push dst (b-57968)
  | 13 | 41 | 49 => next (logic s .q s.regs.rax)
  | 14 => jump .ne 204
  | 15 => load .r13 56
  | 16 => load .rdi 48
  | 17 => add .rdi s.regs.rdi s.regs.rbx
  | 18 => write .rsi s.regs.rbp
  | 19 => compare s.regs.rdi s.regs.rsi
  | 20 => jump .ae 169
  | 21 => store (s.regs.rsp+64) s.regs.rdi
  | 22 => store (s.regs.rsp+72) s.regs.rsi
  | 23 => write .r8 s.regs.rsi
  | 24 => sub .r8 s.regs.r8 s.regs.rdi
  | 25 => write .rcx 8
  | 26 => compare s.regs.r8 s.regs.rcx
  | 27 => if Cc.eval .a s.flags then write .r8 s.regs.rcx else next s
  | 28 => store (s.regs.rsp+40) s.regs.r8
  | 29 => xor .r9
  | 30 => write .rax (Value.writeView .b s.regs.rax (s.mem.readSize .b (s.regs.rdi+s.regs.r9)))
  | 31 => next {s with mem := s.mem.writeSize .b (s.regs.rsp+s.regs.r9+32) (Value.trunc .b s.regs.rax)}
  | 32 => next {s with regs := {s.regs with r9 := s.regs.r9+1},flags := Flags.inc .q s.regs.r9 s.flags}
  | 33 => compare s.regs.r9 s.regs.r8
  | 34 => jump .b 102
  | 35 => write .rdi (s.regs.rsp+32)
  | 36 => write .rsi (s.regs.rsp+40)
  | 39 => load .rdi 64
  | 40 => load .rsi 72
  | 42 => jump .ne 169
  | 43 => load .rax 48
  | 44 => add .rax s.regs.rax s.regs.rdi
  | 45 => load .rdx 56
  | 46 => {s with rip := atOffset b 173}
  | 47 | 55 => xor .rax
  | 48 => xor .rdx
  | 50 => jump .e 199
  | 51 => sub .rax s.regs.rax s.regs.rbx
  | 52 => store s.regs.r12 s.regs.r13
  | 53 => store (s.regs.r12+8) s.regs.rdx
  | 54 => store (s.regs.r12+16) s.regs.rax
  | 56 => {s with rip := atOffset b 204}
  | 57 => write .rax 2
  | 58 => add .rsp s.regs.rsp 88
  | 59 => pop .r15
  | 60 => pop .r14
  | 61 => pop .r13
  | 62 => pop .r12
  | 63 => pop .rbp
  | 64 => pop .rbx
  | 65 => {s with regs := {s.regs with rsp := s.regs.rsp+8},rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

def CanonicalCode (b : Val) := (∀ off < 219, canonical (atOffset b off) = true) ∧
  canonical (b-57968) = true

def ReturnCanonical (s : Cpu) (i : Nat) :=
  i = 65 → canonical (s.mem.readSize .q s.regs.rsp) = true

theorem qMask (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes

theorem scalar0 (b : Val) (s : Cpu) (i : Fin encodings.length)
    (h : 0 ≤ i.val ∧ i.val < 13) (pc : s.rip = atOffset b (offset i)) (live : s.ms = none)
    (code : CanonicalCode b) (ret : ReturnCanonical s i.val) :
    X86.step (inst i) s = scalar b s i.val := by
  have can102 := code.1 102 (by decide)
  have can169 := code.1 169 (by decide)
  have can173 := code.1 173 (by decide)
  have can199 := code.1 199 (by decide)
  have can204 := code.1 204 (by decide)
  have leaf : canonical (b + 18446744073709493648#64) = true := by
    rw [show b + 18446744073709493648#64 = b-57968 by bv_omega];exact code.2
  simp only [atOffset] at can102 can169 can173 can199 can204
  obtain ⟨i,bound⟩ := i
  change 0 ≤ i ∧ i < 13 at h
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get, Regs.set, Value.trunc, Value.writeView, Value.zext,
      Flags.addResult, Flags.subResult, Value.trunc_q, Size.mask, Size.bits, Size.bytes,
      scalar, logic, Cpu.undefBit, Oracle.draw, offset, offsets, atOffset, pc, qMask,
      BitVec.add_assoc, leaf, can102, can169, can173, can199, can204]
  all_goals try (split <;> simp [atOffset, BitVec.add_assoc, leaf, can102, can169, can173, can199, can204])
  all_goals try solve | bv_omega
  all_goals try (simp [ReturnCanonical, BitVec.add_assoc] at ret; simp [ret])




theorem scalar13 (b : Val) (s : Cpu) (i : Fin encodings.length)
    (h : 13 ≤ i.val ∧ i.val < 30) (pc : s.rip = atOffset b (offset i)) (live : s.ms = none)
    (code : CanonicalCode b) (ret : ReturnCanonical s i.val) :
    X86.step (inst i) s = scalar b s i.val := by
  have can102 := code.1 102 (by decide)
  have can169 := code.1 169 (by decide)
  have can173 := code.1 173 (by decide)
  have can199 := code.1 199 (by decide)
  have can204 := code.1 204 (by decide)
  have leaf : canonical (b + 18446744073709493648#64) = true := by
    rw [show b + 18446744073709493648#64 = b-57968 by bv_omega];exact code.2
  simp only [atOffset] at can102 can169 can173 can199 can204
  obtain ⟨i,bound⟩ := i
  change 13 ≤ i ∧ i < 30 at h
  have indices : i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get, Regs.set, Value.trunc, Value.writeView, Value.zext,
      Flags.addResult, Flags.subResult, Value.trunc_q, Size.mask, Size.bits, Size.bytes,
      scalar, logic, Cpu.undefBit, Oracle.draw, offset, offsets, atOffset, pc, qMask,
      BitVec.add_assoc, leaf, can102, can169, can173, can199, can204]
  all_goals try (split <;> simp [atOffset, BitVec.add_assoc, leaf, can102, can169, can173, can199, can204])
  all_goals try solve | bv_omega
  all_goals try (simp [ReturnCanonical, BitVec.add_assoc] at ret; simp [ret])




theorem scalar30 (b : Val) (s : Cpu) (i : Fin encodings.length)
    (h : 30 ≤ i.val ∧ i.val < 39) (pc : s.rip = atOffset b (offset i)) (live : s.ms = none)
    (code : CanonicalCode b) (ret : ReturnCanonical s i.val) :
    X86.step (inst i) s = scalar b s i.val := by
  have can102 := code.1 102 (by decide)
  have can169 := code.1 169 (by decide)
  have can173 := code.1 173 (by decide)
  have can199 := code.1 199 (by decide)
  have can204 := code.1 204 (by decide)
  have leaf : canonical (b + 18446744073709493648#64) = true := by
    rw [show b + 18446744073709493648#64 = b-57968 by bv_omega];exact code.2
  simp only [atOffset] at can102 can169 can173 can199 can204
  obtain ⟨i,bound⟩ := i
  change 30 ≤ i ∧ i < 39 at h
  have indices : i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get, Regs.set, Value.trunc, Value.writeView, Value.zext,
      Flags.addResult, Flags.subResult, Value.trunc_q, Size.mask, Size.bits, Size.bytes,
      scalar, logic, Cpu.undefBit, Oracle.draw, offset, offsets, atOffset, pc, qMask,
      BitVec.add_assoc, leaf, can102, can169, can173, can199, can204]
  all_goals try (split <;> simp [atOffset, BitVec.add_assoc, leaf, can102, can169, can173, can199, can204])
  all_goals try solve | bv_omega
  all_goals try (simp [ReturnCanonical, BitVec.add_assoc] at ret; simp [ret])




theorem scalar39 (b : Val) (s : Cpu) (i : Fin encodings.length)
    (h : 39 ≤ i.val ∧ i.val < 58) (pc : s.rip = atOffset b (offset i)) (live : s.ms = none)
    (code : CanonicalCode b) (ret : ReturnCanonical s i.val) :
    X86.step (inst i) s = scalar b s i.val := by
  have can102 := code.1 102 (by decide)
  have can169 := code.1 169 (by decide)
  have can173 := code.1 173 (by decide)
  have can199 := code.1 199 (by decide)
  have can204 := code.1 204 (by decide)
  have leaf : canonical (b + 18446744073709493648#64) = true := by
    rw [show b + 18446744073709493648#64 = b-57968 by bv_omega];exact code.2
  simp only [atOffset] at can102 can169 can173 can199 can204
  obtain ⟨i,bound⟩ := i
  change 39 ≤ i ∧ i < 58 at h
  have indices : i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get, Regs.set, Value.trunc, Value.writeView, Value.zext,
      Flags.addResult, Flags.subResult, Value.trunc_q, Size.mask, Size.bits, Size.bytes,
      scalar, logic, Cpu.undefBit, Oracle.draw, offset, offsets, atOffset, pc, qMask,
      BitVec.add_assoc, leaf, can102, can169, can173, can199, can204]
  all_goals try (split <;> simp [atOffset, BitVec.add_assoc, leaf, can102, can169, can173, can199, can204])
  all_goals try solve | bv_omega
  all_goals try (simp [ReturnCanonical, BitVec.add_assoc] at ret; simp [ret])




theorem scalar58 (b : Val) (s : Cpu) (i : Fin encodings.length)
    (h : 58 ≤ i.val ∧ i.val < 66) (pc : s.rip = atOffset b (offset i)) (live : s.ms = none)
    (code : CanonicalCode b) (ret : ReturnCanonical s i.val) :
    X86.step (inst i) s = scalar b s i.val := by
  have can102 := code.1 102 (by decide)
  have can169 := code.1 169 (by decide)
  have can173 := code.1 173 (by decide)
  have can199 := code.1 199 (by decide)
  have can204 := code.1 204 (by decide)
  have leaf : canonical (b + 18446744073709493648#64) = true := by
    rw [show b + 18446744073709493648#64 = b-57968 by bv_omega];exact code.2
  simp only [atOffset] at can102 can169 can173 can199 can204
  obtain ⟨i,bound⟩ := i
  change 58 ≤ i ∧ i < 66 at h
  have indices : i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get, Regs.set, Value.trunc, Value.writeView, Value.zext,
      Flags.addResult, Flags.subResult, Value.trunc_q, Size.mask, Size.bits, Size.bytes,
      scalar, logic, Cpu.undefBit, Oracle.draw, offset, offsets, atOffset, pc, qMask,
      BitVec.add_assoc, leaf, can102, can169, can173, can199, can204]
  all_goals try (split <;> simp [atOffset, BitVec.add_assoc, leaf, can102, can169, can173, can199, can204])
  all_goals try solve | bv_omega
  all_goals try (simp [ReturnCanonical, BitVec.add_assoc] at ret; simp [ret])



end Quic.V2.X86_64
