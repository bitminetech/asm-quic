import Proofs.QuicCvPutX86_64Steps

namespace Quic.CvPut.X86_64

open X86 Quic.Baseline
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

def logic (s : Cpu) (sz : Size) (x : Val) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic sz x s.undefBit.1 s.flags}

set_option maxHeartbeats 5200000

def scalar (b : Val) (s : Cpu) (i : Nat) : Cpu :=
  let dst := atOffset b offsets[i+1]!
  let next := fun (t : Cpu) => {t with rip := dst}
  let write := fun (r : GPR) v => next {s with regs := s.regs.set r v}
  let compare := fun x y => next {s with flags := Flags.sub .q x y s.flags}
  let jump := fun (c : Cc) off =>
    {s with rip := if c.eval s.flags then atOffset b off else dst}
  let store := fun off v => next {s with mem := s.mem.writeSize .q (atOffset s.regs.rdx off) v}
  match i with
  | 0 => compare (s.mem.readSize .q s.regs.rdx) 154
  | 1 => jump .b 172
  | 2 => store 8 24
  | 3 => store 16 130
  | 4 => write .r8 0x2020202020202020
  | 5 => store 24 s.regs.r8
  | 6 => store 32 s.regs.r8
  | 7 => store 40 s.regs.r8
  | 8 => store 48 s.regs.r8
  | 9 => store 56 s.regs.r8
  | 10 => store 64 s.regs.r8
  | 11 => store 72 s.regs.r8
  | 12 => store 80 s.regs.r8
  | 13 => write .r8 0x2c332e3120534c54
  | 14 => store 88 s.regs.r8
  | 15 => compare (s.mem.readSize .q s.regs.rdi) 0
  | 16 => jump .e 103
  | 17 => write .r8 0x2072657672657320
  | 18 => {s with rip := atOffset b 113}
  | 19 => write .r8 0x20746e65696c6320
  | 20 => store 96 s.regs.r8
  | 21 => write .r8 0x6369666974726543
  | 22 => store 104 s.regs.r8
  | 23 => write .r8 0x6669726556657461
  | 24 => store 112 s.regs.r8
  | 25 => next {s with mem := s.mem.writeSize .w (atOffset s.regs.rdx 120) 121}
  | 26 => next {(logic s .d 0) with regs := {s.regs with rcx := 0}}
  | 32 => next {(logic s .d 0) with regs := {s.regs with rax := 0}}
  | 33 | 35 => {s with regs := {s.regs with rsp := atOffset s.regs.rsp 8}, rip := s.mem.readSize .q s.regs.rsp}
  | 34 => write .rax 1
  | _ => s

def InScalar (i : Nat) : Prop := i < 36 ∧ (i < 27 ∨ 32 ≤ i)

def CanonicalCode (b : Val) : Prop := ∀ off < image.length, canonical (atOffset b off) = true

def ReturnCanonical (s : Cpu) (i : Nat) : Prop :=
  (i = 33 ∨ i = 35) → canonical (s.mem.readSize .q s.regs.rsp) = true

theorem scalarDecoded (b : Val) (s : Cpu) (i : Fin encodings.length)
    (index : InScalar i.val) (pc : s.rip = atOffset b (offset i)) (live : s.ms = none)
    (code : CanonicalCode b) (ret : ReturnCanonical s i.val) :
    X86.step (inst i) s = scalar b s i.val := by
  have canBad := code 103 (by decide)
  have canShort := code 172 (by decide)
  have canJump := code 113 (by decide)
  simp only [atOffset] at canBad canShort canJump
  obtain ⟨i, bound⟩ := i
  change i < 36 ∧ (i < 27 ∨ 32 ≤ i) at index
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get,
      Regs.set, Value.trunc, Value.writeView, Value.zext, Flags.addResult, Flags.subResult,
      Value.trunc_q, Size.mask, Size.bits, Size.bytes, scalar, logic, Flags.shiftCount,
      Cpu.undefBit, Oracle.draw,
      offset, offsets, offsetAdvance, atOffset, pc, qMask, BitVec.add_assoc, canBad, canShort, canJump]
  all_goals try (split <;> simp [atOffset, BitVec.add_assoc, canBad, canShort, canJump])
  all_goals
    try (simp [ReturnCanonical, BitVec.add_assoc] at ret; simp [ret])
  all_goals try congr 1
  all_goals try solve | bv_normalize

end Quic.CvPut.X86_64
