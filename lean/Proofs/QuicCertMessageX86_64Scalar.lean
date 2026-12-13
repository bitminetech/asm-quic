import Proofs.QuicCertMessageX86_64Loop

namespace Quic.CertMessage.X86_64

open X86 Quic.Baseline
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

def logic (s : Cpu) (sz : Size) (x : Val) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic sz x s.undefBit.1 s.flags}

def shiftRight (s : Cpu) : Cpu :=
  let w := s.regs.r8
  let v := w >>> 8
  let a := s.undefBit
  let b := a.2.undefBit
  let c := b.2.undefBit
  {c.2 with regs := {s.regs with r8 := v}, flags := Flags.shiftFlags .shr .q w v 8 a.1 b.1 c.1 s.flags}

def scalar (b : Val) (s : Cpu) (i : Nat) : Cpu :=
  let dst := atOffset b offsets[i+1]!
  let next := fun (t : Cpu) => {t with rip := dst}
  let write := fun (r : GPR) v => next {s with regs := s.regs.set r v}
  let compare := fun x y => next {s with flags := Flags.sub .q x y s.flags}
  let jump := fun (c : Cc) off =>
    {s with rip := if c.eval s.flags then atOffset b off else dst}
  let store := fun off v => next {s with mem := s.mem.write (atOffset s.regs.rdx off) v}
  match i with
  | 0 => write .rax (s.mem.readSize .q s.regs.rsi)
  | 1 => next (logic s .q s.regs.rax)
  | 2 => jump .e 167
  | 3 => compare s.regs.rax 512
  | 4 => jump .a 167
  | 5 => compare s.regs.rax (s.mem.readSize .q (atOffset s.regs.rsi 8))
  | 6 => jump .a 167
  | 7 => write .r8 (s.mem.readSize .q (atOffset s.regs.rsi 16))
  | 8 => write .r9 (s.mem.readSize .q (atOffset s.regs.rsi 24))
  | 9 => compare s.regs.r8 s.regs.r9
  | 10 => jump .a 167
  | 11 => next {s with regs := {s.regs with r9 := s.regs.r9 - s.regs.r8}, flags := Flags.sub .q s.regs.r9 s.regs.r8 s.flags}
  | 12 => write .r10 (atOffset s.regs.rax 13)
  | 13 => compare s.regs.r9 s.regs.r10
  | 14 => jump .b 161
  | 15 => next {s with regs := {s.regs with rdx := s.regs.rdx + s.regs.r8}, flags := Flags.add .q s.regs.rdx s.regs.r8 s.flags}
  | 16 => store 0 11
  | 17 => store 1 0
  | 18 => write .r8 (atOffset s.regs.rax 9)
  | 19 => store 3 (s.regs.r8.setWidth 8)
  | 20 => next (shiftRight s)
  | 21 => store 2 (s.regs.r8.setWidth 8)
  | 22 => store 4 0
  | 23 => store 5 0
  | 24 => write .r8 (atOffset s.regs.rax 5)
  | 25 => store 7 (s.regs.r8.setWidth 8)
  | 26 => next (shiftRight s)
  | 27 => store 6 (s.regs.r8.setWidth 8)
  | 28 => store 8 0
  | 29 => store 10 (s.regs.rax.setWidth 8)
  | 30 => write .r8 s.regs.rax
  | 31 => next (shiftRight s)
  | 32 => store 9 (s.regs.r8.setWidth 8)
  | 33 => next {s with regs := {s.regs with rdx := atOffset s.regs.rdx 11}, flags := Flags.add .q s.regs.rdx 11 s.flags}
  | 40 => store 0 0
  | 41 => store 1 0
  | 42 => next {s with mem := s.mem.writeSize .q s.regs.rcx s.regs.r10}
  | 43 => next {(logic s .d 0) with regs := {s.regs with rax := 0}}
  | 44 => {s with regs := {s.regs with rsp := atOffset s.regs.rsp 8}, rip := s.mem.readSize .q s.regs.rsp}
  | 45 => write .rax 1
  | 46 => {s with regs := {s.regs with rsp := atOffset s.regs.rsp 8}, rip := s.mem.readSize .q s.regs.rsp}
  | 47 => write .rax 2
  | 48 => {s with regs := {s.regs with rsp := atOffset s.regs.rsp 8}, rip := s.mem.readSize .q s.regs.rsp}
  | _ => s

def InScalar (i : Nat) : Prop := i < 49 ∧ (i < 34 ∨ 40 ≤ i)

def CanonicalCode (b : Val) : Prop := ∀ off < image.length, canonical (atOffset b off) = true

def ReturnCanonical (s : Cpu) (i : Nat) : Prop :=
  (i = 44 ∨ i = 46 ∨ i = 48) → canonical (s.mem.readSize .q s.regs.rsp) = true

theorem scalarDecoded (b : Val) (s : Cpu) (i : Fin encodings.length)
    (index : InScalar i.val) (pc : s.rip = atOffset b (offset i)) (live : s.ms = none)
    (code : CanonicalCode b) (ret : ReturnCanonical s i.val) :
    X86.step (inst i) s = scalar b s i.val := by
  have canBad := code 167 (by decide)
  have canShort := code 161 (by decide)
  simp only [atOffset] at canBad canShort
  obtain ⟨i, bound⟩ := i
  change i < 49 ∧ (i < 34 ∨ 40 ≤ i) at index
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get,
      Regs.set, Value.trunc, Value.writeView, Value.zext, Flags.addResult, Flags.subResult,
      Value.trunc_q, Size.mask, Size.bits, Size.bytes, scalar, logic, shiftRight, Flags.shiftCount,
      Cpu.undefBit, Oracle.draw, Mem.readSize, Mem.readN, Mem.writeSize, Mem.writeN,
      offset, offsets, offsetAdvance, atOffset, pc, qMask, BitVec.add_assoc, canBad, canShort]
  all_goals try (split <;> simp [atOffset, BitVec.add_assoc, canBad, canShort])
  all_goals
    try (simp [ReturnCanonical, Mem.readSize, Size.bytes, Mem.readN, BitVec.add_assoc] at ret; simp [ret])
  all_goals try congr 1
  all_goals try solve | bv_normalize

end Quic.CertMessage.X86_64
