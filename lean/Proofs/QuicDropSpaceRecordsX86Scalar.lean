import Proofs.QuicDropSpaceRecordsX86Fetch

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def shr (s : Cpu) (n : Nat) :=
  let x := s.regs.rcx
  let v := x >>> n
  let a := s.undefBit
  let b := a.2.undefBit
  let c := b.2.undefBit
  {c.2 with regs := {s.regs with rcx := v},flags := Flags.shiftFlags .shr .q x v n a.1 b.1 c.1 s.flags}

def logic (s : Cpu) (sz : Size) (x : Val) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic sz x s.undefBit.1 s.flags}

def scalar (b : Val) (s : Cpu) (i : Nat) : Cpu :=
  let dst := addr b offsets[i+1]!
  let next := fun (t : Cpu) => {t with rip := dst}
  let write := fun (r : GPR) v => next {s with regs := s.regs.set r v}
  let push := fun (v : Val) (rip : Val) => {s with rip := rip, regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) v}
  let pop := fun r => next {s with regs := ({s.regs with rsp := s.regs.rsp+8} : Regs).set r (s.mem.readSize .q s.regs.rsp)}
  let compare := fun x y => next {s with flags := Flags.sub .q x y s.flags}
  let jump := fun (c : Cc) off =>
    {s with rip := if c.eval s.flags then addr b off else dst}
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
  | 6 => sub .rsp s.regs.rsp 56
  | 7 => write .r15 s.regs.rdi
  | 8 => write .rbx (s.mem.readSize .q s.regs.rsi)
  | 9 => add .rbx s.regs.rbx s.regs.r15
  | 10 => write .rbp (s.mem.readSize .q (s.regs.rsi+8))
  | 11 => xor .r12
  | 12 => compare s.regs.r12 (s.mem.readSize .q (s.regs.rbx+2216))
  | 13 => jump .ae 163
  | 14 => write .rdi s.regs.r12
  | 15 => store (s.regs.rsp+32) s.regs.rdi
  | 16 => write .rdi s.regs.rbx
  | 17 => write .rsi (s.regs.rsp+32)
  | 18 => write .rdx (s.regs.rsp+40)
  | 19 => push dst (b-736)
  | 20 => load .rax 40
  | 21 => add .rax s.regs.rax s.regs.r15
  | 22 => next {s with regs := {s.regs with r12 := s.regs.r12+1},flags := Flags.inc .q s.regs.r12 s.flags}
  | 23 => write .r13 (s.mem.readSize .q (s.regs.rax+16))
  | 24 => next (logic s .q (s.regs.r13 &&& 0x1000000))
  | 25 | 37 => jump .e 30
  | 26 | 31 | 34 => write .rcx s.regs.r13
  | 27 => next (shr s 16)
  | 28 =>
    let v := s.regs.rcx &&& 255
    next {(logic s .d v) with regs := s.regs.set .rcx v}
  | 29 => compare s.regs.rcx s.regs.rbp
  | 30 => jump .ne 30
  | 32 =>
    let v := s.regs.rcx &&& 0xfffffffffeffffff
    next {(logic s .q v) with regs := s.regs.set .rcx v}
  | 33 => store (s.regs.rax+16) s.regs.rcx
  | 35 => next (shr s 24)
  | 36 => next (logic s .b (s.regs.rcx &&& 4))
  | 38 => write .rcx (s.regs.r13 &&& 65535)
  | 39 => write .rdx (s.mem.readSize .q (s.regs.rbx+2224))
  | 40 => sub .rdx s.regs.rdx s.regs.rcx
  | 41 => jump .ae 151
  | 42 => xor .rdx
  | 43 => store (s.regs.rbx+2224) s.regs.rdx
  | 44 => {s with rip := addr b 30}
  | 45 => write .rsi s.regs.rbp
  | 46 => store (s.regs.rsp+32) s.regs.rsi
  | 47 => write .rdi (s.regs.rsp+32)
  | 48 => write .rsi (s.regs.rsp+40)
  | 49 => push dst (b-2656)
  | 50 => load .rax 40
  | 51 => write .rax (s.regs.rbx+s.regs.rax)
  | 52 => store (s.regs.rax+488) 0
  | 53 => compare (s.mem.readSize .q (s.regs.rbx+2216)) 0
  | 54 => jump .e 238
  | 55 => write .rdi (s.regs.rbx+2200)
  | 56 => write .rsi (s.mem.readSize .q (s.regs.rbx+2192))
  | 57 => add .rsi s.regs.rsi s.regs.r15
  | 58 => push dst (b-80)
  | 59 => xor .rax
  | 60 => add .rsp s.regs.rsp 56
  | 61 => pop .r15
  | 62 => pop .r14
  | 63 => pop .r13
  | 64 => pop .r12
  | 65 => pop .rbp
  | 66 => pop .rbx
  | 67 => {s with regs := {s.regs with rsp := s.regs.rsp+8},rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

def CanonicalCode (b : Val) := (∀ off < 255, canonical (addr b off) = true) ∧
  canonical (b-736) = true ∧ canonical (b-2656) = true ∧ canonical (b-80) = true

def ReturnCanonical (s : Cpu) (i : Nat) :=
  i = 67 → canonical (s.mem.readSize .q s.regs.rsp) = true

theorem qMask (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes

theorem scalar0 (b : Val) (s : Cpu) (i : Fin encodings.length)
    (h : 0 ≤ i.val ∧ i.val < 14) (pc : s.rip = addr b (off i)) (live : s.ms = none)
    (code : CanonicalCode b) (ret : ReturnCanonical s i.val) :
    X86.step (inst i) s = scalar b s i.val := by
  have can30 := code.1 30 (by decide)
  have can151 := code.1 151 (by decide)
  have can163 := code.1 163 (by decide)
  have can238 := code.1 238 (by decide)
  have leaf0 : canonical (b + 18446744073709550880#64) = true := by
    rw [show b + 18446744073709550880#64 = b-736 by bv_omega];exact code.2.1
  have leaf1 : canonical (b + 18446744073709548960#64) = true := by
    rw [show b + 18446744073709548960#64 = b-2656 by bv_omega];exact code.2.2.1
  have leaf2 : canonical (b + 18446744073709551536#64) = true := by
    rw [show b + 18446744073709551536#64 = b-80 by bv_omega];exact code.2.2.2
  simp only [addr] at can30 can151 can163 can238
  obtain ⟨i,bound⟩ := i
  change 0 ≤ i ∧ i < 14 at h
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get, Regs.set, Value.trunc, Value.writeView, Value.zext,
      Flags.addResult, Flags.subResult, Value.trunc_q, Size.mask, Size.bits, Size.bytes,
      scalar, shr, logic, BitVec.and_assoc,
      show Flags.shiftCount .q 16#8 = 16 from rfl, show Flags.shiftCount .q 24#8 = 24 from rfl, Cpu.undefBit, Oracle.draw, off, offsets, addr, pc, qMask,
      BitVec.add_assoc, leaf0, leaf1, leaf2, can30, can151, can163, can238]
  all_goals try (split <;> simp [addr, BitVec.add_assoc, leaf0, leaf1, leaf2, can30, can151, can163, can238])
  all_goals try solve | bv_omega
  all_goals try (simp [ReturnCanonical, BitVec.add_assoc] at ret; simp [ret])



theorem scalar14 (b : Val) (s : Cpu) (i : Fin encodings.length)
    (h : 14 ≤ i.val ∧ i.val < 26) (pc : s.rip = addr b (off i)) (live : s.ms = none)
    (code : CanonicalCode b) (ret : ReturnCanonical s i.val) :
    X86.step (inst i) s = scalar b s i.val := by
  have can30 := code.1 30 (by decide)
  have can151 := code.1 151 (by decide)
  have can163 := code.1 163 (by decide)
  have can238 := code.1 238 (by decide)
  have leaf0 : canonical (b + 18446744073709550880#64) = true := by
    rw [show b + 18446744073709550880#64 = b-736 by bv_omega];exact code.2.1
  have leaf1 : canonical (b + 18446744073709548960#64) = true := by
    rw [show b + 18446744073709548960#64 = b-2656 by bv_omega];exact code.2.2.1
  have leaf2 : canonical (b + 18446744073709551536#64) = true := by
    rw [show b + 18446744073709551536#64 = b-80 by bv_omega];exact code.2.2.2
  simp only [addr] at can30 can151 can163 can238
  obtain ⟨i,bound⟩ := i
  change 14 ≤ i ∧ i < 26 at h
  have indices : i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get, Regs.set, Value.trunc, Value.writeView, Value.zext,
      Flags.addResult, Flags.subResult, Value.trunc_q, Size.mask, Size.bits, Size.bytes,
      scalar, shr, logic, BitVec.and_assoc,
      show Flags.shiftCount .q 16#8 = 16 from rfl, show Flags.shiftCount .q 24#8 = 24 from rfl, Cpu.undefBit, Oracle.draw, off, offsets, addr, pc, qMask,
      BitVec.add_assoc, leaf0, leaf1, leaf2, can30, can151, can163, can238]
  all_goals try (split <;> simp [addr, BitVec.add_assoc, leaf0, leaf1, leaf2, can30, can151, can163, can238])
  all_goals try solve | bv_omega
  all_goals try (simp [ReturnCanonical, BitVec.add_assoc] at ret; simp [ret])



theorem scalar26 (b : Val) (s : Cpu) (i : Fin encodings.length)
    (h : 26 ≤ i.val ∧ i.val < 39) (pc : s.rip = addr b (off i)) (live : s.ms = none)
    (code : CanonicalCode b) (ret : ReturnCanonical s i.val) :
    X86.step (inst i) s = scalar b s i.val := by
  have can30 := code.1 30 (by decide)
  have can151 := code.1 151 (by decide)
  have can163 := code.1 163 (by decide)
  have can238 := code.1 238 (by decide)
  have leaf0 : canonical (b + 18446744073709550880#64) = true := by
    rw [show b + 18446744073709550880#64 = b-736 by bv_omega];exact code.2.1
  have leaf1 : canonical (b + 18446744073709548960#64) = true := by
    rw [show b + 18446744073709548960#64 = b-2656 by bv_omega];exact code.2.2.1
  have leaf2 : canonical (b + 18446744073709551536#64) = true := by
    rw [show b + 18446744073709551536#64 = b-80 by bv_omega];exact code.2.2.2
  simp only [addr] at can30 can151 can163 can238
  obtain ⟨i,bound⟩ := i
  change 26 ≤ i ∧ i < 39 at h
  have indices : i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get, Regs.set, Value.trunc, Value.writeView, Value.zext,
      Flags.addResult, Flags.subResult, Value.trunc_q, Size.mask, Size.bits, Size.bytes,
      scalar, shr, logic, BitVec.and_assoc,
      show Flags.shiftCount .q 16#8 = 16 from rfl, show Flags.shiftCount .q 24#8 = 24 from rfl, Cpu.undefBit, Oracle.draw, off, offsets, addr, pc, qMask,
      BitVec.add_assoc, leaf0, leaf1, leaf2, can30, can151, can163, can238]
  all_goals try (split <;> simp [addr, BitVec.add_assoc, leaf0, leaf1, leaf2, can30, can151, can163, can238])
  all_goals try solve | bv_omega
  all_goals try (simp [ReturnCanonical, BitVec.add_assoc] at ret; simp [ret])



theorem scalar39 (b : Val) (s : Cpu) (i : Fin encodings.length)
    (h : 39 ≤ i.val ∧ i.val < 55) (pc : s.rip = addr b (off i)) (live : s.ms = none)
    (code : CanonicalCode b) (ret : ReturnCanonical s i.val) :
    X86.step (inst i) s = scalar b s i.val := by
  have can30 := code.1 30 (by decide)
  have can151 := code.1 151 (by decide)
  have can163 := code.1 163 (by decide)
  have can238 := code.1 238 (by decide)
  have leaf0 : canonical (b + 18446744073709550880#64) = true := by
    rw [show b + 18446744073709550880#64 = b-736 by bv_omega];exact code.2.1
  have leaf1 : canonical (b + 18446744073709548960#64) = true := by
    rw [show b + 18446744073709548960#64 = b-2656 by bv_omega];exact code.2.2.1
  have leaf2 : canonical (b + 18446744073709551536#64) = true := by
    rw [show b + 18446744073709551536#64 = b-80 by bv_omega];exact code.2.2.2
  simp only [addr] at can30 can151 can163 can238
  obtain ⟨i,bound⟩ := i
  change 39 ≤ i ∧ i < 55 at h
  have indices : i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get, Regs.set, Value.trunc, Value.writeView, Value.zext,
      Flags.addResult, Flags.subResult, Value.trunc_q, Size.mask, Size.bits, Size.bytes,
      scalar, shr, logic, BitVec.and_assoc,
      show Flags.shiftCount .q 16#8 = 16 from rfl, show Flags.shiftCount .q 24#8 = 24 from rfl, Cpu.undefBit, Oracle.draw, off, offsets, addr, pc, qMask,
      BitVec.add_assoc, leaf0, leaf1, leaf2, can30, can151, can163, can238]
  all_goals try (split <;> simp [addr, BitVec.add_assoc, leaf0, leaf1, leaf2, can30, can151, can163, can238])
  all_goals try solve | bv_omega
  all_goals try (simp [ReturnCanonical, BitVec.add_assoc] at ret; simp [ret])



theorem scalar55 (b : Val) (s : Cpu) (i : Fin encodings.length)
    (h : 55 ≤ i.val ∧ i.val < 68) (pc : s.rip = addr b (off i)) (live : s.ms = none)
    (code : CanonicalCode b) (ret : ReturnCanonical s i.val) :
    X86.step (inst i) s = scalar b s i.val := by
  have can30 := code.1 30 (by decide)
  have can151 := code.1 151 (by decide)
  have can163 := code.1 163 (by decide)
  have can238 := code.1 238 (by decide)
  have leaf0 : canonical (b + 18446744073709550880#64) = true := by
    rw [show b + 18446744073709550880#64 = b-736 by bv_omega];exact code.2.1
  have leaf1 : canonical (b + 18446744073709548960#64) = true := by
    rw [show b + 18446744073709548960#64 = b-2656 by bv_omega];exact code.2.2.1
  have leaf2 : canonical (b + 18446744073709551536#64) = true := by
    rw [show b + 18446744073709551536#64 = b-80 by bv_omega];exact code.2.2.2
  simp only [addr] at can30 can151 can163 can238
  obtain ⟨i,bound⟩ := i
  change 55 ≤ i ∧ i < 68 at h
  have indices : i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 ∨ i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 := by omega
  rcases indices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Cpu.push, Cpu.popValue,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get, Regs.set, Value.trunc, Value.writeView, Value.zext,
      Flags.addResult, Flags.subResult, Value.trunc_q, Size.mask, Size.bits, Size.bytes,
      scalar, shr, logic, BitVec.and_assoc,
      show Flags.shiftCount .q 16#8 = 16 from rfl, show Flags.shiftCount .q 24#8 = 24 from rfl, Cpu.undefBit, Oracle.draw, off, offsets, addr, pc, qMask,
      BitVec.add_assoc, leaf0, leaf1, leaf2, can30, can151, can163, can238]
  all_goals try (split <;> simp [addr, BitVec.add_assoc, leaf0, leaf1, leaf2, can30, can151, can163, can238])
  all_goals try solve | bv_omega
  all_goals try (simp [ReturnCanonical, BitVec.add_assoc] at ret; simp [ret])



end Quic.DropSpaceRecords.X86_64
