import Models.QuicStreamFindX86
import Proofs.QuicStreamFindReference
import Proofs.QuicRd8X86_64
import X86.Theorems

namespace Quic.StreamFind.X86_64

open X86
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

def instructionAt (offset : Nat) : Instr :=
  (decode ((image .linuxX86).drop offset)).getD ⟨.ret, 1⟩

def executeAt (offset : Nat) (s : Cpu) : Cpu :=
  step (instructionAt offset) s

theorem initial_words (s : Cpu) (live : s.ms = none) :
    executeAt 10 (executeAt 7 (executeAt 0 s)) =
      { s with
        regs := { s.regs with
          r8 := s.mem.readSize .q (s.regs.rdi + 928)
          rax := s.mem.readSize .q s.regs.rsi
          rdx := s.mem.readSize .q s.regs.rdx }
        rip := s.rip + 13 } := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdx}), 3⟩
    (step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
      (step ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 928}), 7⟩ s)) = _
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
    BitVec.and_allOnes, BitVec.add_assoc] <;> rfl

private theorem mask64 (word : Val) : word &&& 18446744073709551615#64 = word :=
  BitVec.and_allOnes

private theorem zero_sub (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, mask64]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  bv_omega

theorem sentinel_check (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + 32#64) = true) :
    executeAt 17 (executeAt 13 s) =
      {s with flags := Flags.sub .q s.regs.rax (-1) s.flags,
              rip := if s.regs.rax = noneWord then s.rip + 32 else s.rip + 6} := by
  change step ⟨.jcc .e 26, 2⟩ (step ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ s) = _
  by_cases hit : s.regs.rax = 18446744073709551615#64 <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cc.eval, zero_sub,
    Cpu.setRipChecked, Regs.get, Value.trunc, Size.mask, BitVec.and_allOnes,
    BitVec.add_assoc, noneWord, canonicalTarget, mask64, hit]

private theorem imulIndex (index : Val) (small : index.toNat < 1048576) :
    (Value.imulPair .q index 352).1 = index * 352 := by
  unfold Value.imulPair
  apply BitVec.eq_of_toNat_eq
  simp [Value.sval, Value.uval, Value.trunc, Size.mask, Size.bits, mask64, BitVec.toNat_mul]
  have hi : Value.msb .q index = false := by
    change index.msb = false
    rw [BitVec.msb_eq_decide]
    exact decide_eq_false (by omega)
  rw [hi, show Value.msb .q 352#64 = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  rfl


def strideState (s : Cpu) : Cpu :=
  let (sf, s₁) := s.undefBit
  let (zf, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  let (pf, s₄) := s₃.undefBit
  {s₄ with
    regs := {s.regs with rax := s.regs.rax * 352}
    flags := Flags.mulFlags (Value.imulOverflow .q s.regs.rax 352) sf zf af pf s.flags
    rip := s.rip + 7}

theorem stride_effect (s : Cpu) (live : s.ms = none) (small : s.regs.rax.toNat < 1048576) :
    executeAt 19 s = strideState s := by
  change step ⟨.imulr .q .rax (.reg .rax) (some 352), 7⟩ s = _
  have encodable : (Size.q != Size.b) = true := by decide
  simp [strideState, step, Cpu.stopped, live, Op.lockIllegal, imulrEncodable, encodable,
    Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
    BitVec.and_allOnes, mask64]
  exact imulIndex s.regs.rax small

structure LoopContext where
  state : Val
  table : Val
  query : Val
  output : Val
  stack : Val
  memory : Mem
  saved : List Val
  ambient : Val × Val × Xmms × BitVec 32 × Mmxs × Bool

def loopContext (s : Cpu) : LoopContext :=
  ⟨s.regs.rdi, s.regs.r8, s.regs.rdx, s.regs.rcx, s.regs.rsp, s.mem,
    saved s, ambient s⟩

theorem slot_address (s : Cpu) (live : s.ms = none) (small : s.regs.rax.toNat < 1048576) :
    let t := executeAt 29 (executeAt 26 (executeAt 19 s))
    t.regs.rax = StreamAt.result s.regs.r8 s.regs.rax ∧
    t.regs.r9 = s.regs.rdi + StreamAt.result s.regs.r8 s.regs.rax ∧
    t.rip = s.rip + 14 ∧ loopContext t = loopContext s ∧ t.ms = none := by
  have addInstr : instructionAt 26 = ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩ := rfl
  have addressInstr : instructionAt 29 = ⟨.lea .q .r9 {base := some .rdi, index := some .rax}, 4⟩ := rfl
  unfold executeAt
  rw [addressInstr, addInstr, ← show executeAt 19 s = step (instructionAt 19) s from rfl,
    stride_effect s live small]
  simp [strideState, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
    BitVec.and_allOnes, mask64, Scale.toVal, Flags.addResult, Flags.add, Flags.fromResult, Flags.mulFlags, Cpu.undefBit,
    BitVec.add_assoc, offset_eq, loopContext, saved, ambient]
  exact offset_eq s.regs.r8 s.regs.rax

theorem id_check (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + 12#64) = true) :
    let id := s.mem.readSize .q (s.regs.r9 + 32)
    executeAt 37 (executeAt 33 s) =
      {s with flags := Flags.sub .q id s.regs.rdx s.flags,
              rip := if id = s.regs.rdx then s.rip + 12 else s.rip + 6} := by
  change step ⟨.jcc .e 6, 2⟩
    (step ⟨.bin .cmp .q (.mem {base := some .r9, disp := 32}) (.reg .rdx), 4⟩ s) = _
  by_cases hit : s.mem.readSize .q (s.regs.r9 + 32#64) = s.regs.rdx <;>
    simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cc.eval, zero_sub,
      Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, mask64,
      BitVec.add_assoc, canonicalTarget, hit]

theorem follow_next (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip - 26#64) = true) :
    executeAt 43 (executeAt 39 s) =
      {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r9 + 24)},
              rip := s.rip - 26} := by
  change step ⟨.jmp (.rel (-32)), 2⟩
    (step ⟨.mov .q (.reg .rax) (.mem {base := some .r9, disp := 24}), 4⟩ s) = _
  have equivalent : s.rip + 18446744073709551590#64 = s.rip - 26#64 := by bv_omega
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView,
    Size.mask, mask64, BitVec.add_assoc, equivalent, canonicalTarget] <;> rfl

theorem write_offset (s : Cpu) (live : s.ms = none) :
    executeAt 45 s = {s with mem := s.mem.writeSize .q s.regs.rcx s.regs.rax, rip := s.rip + 3} := by
  change step ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩ s = _
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setReg,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, mask64]

theorem clear_status (s : Cpu) (live : s.ms = none) :
    executeAt 48 s = Quic.Rd8.X86_64.cleared s := by
  exact Quic.Rd8.X86_64.clearRax s live

theorem return_to (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    executeAt 50 s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8},
                     rip := s.mem.readSize .q s.regs.rsp} := by
  exact Quic.Rd8.X86_64.ret s live target

def x86InstructionOffsets : List Nat :=
  [0,7,10,13,17,19,26,29,33,37,39,43,45,48,50]

theorem fetchSelected (profile : Quic.Put24.Contract.Profile)
    (x86 : profile = .linuxX86 ∨ profile = .windowsX86 ∨ profile = .macosX86)
    (entry : Val) (s : Cpu) (offset : Nat) (site : offset ∈ x86InstructionOffsets)
    (code : imageInMemory entry s.mem = image profile)
    (pc : s.rip = entry + BitVec.ofNat 64 offset) :
    fetch entry s = some (instructionAt offset) := by
  have images : image profile = image .linuxX86 := by
    rcases x86 with rfl | rfl | rfl <;> rfl
  have bound : offset < 2^64 := by
    have bounded : ∀ n ∈ x86InstructionOffsets, n < 2^64 := by decide
    exact bounded offset site
  unfold fetch
  rw [code, images, pc, BitVec.add_comm entry, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  have valid : ∀ n ∈ x86InstructionOffsets,
      decode ((image .linuxX86).drop n) = some (instructionAt n) := by
    decide
  exact valid offset site

end Quic.StreamFind.X86_64
