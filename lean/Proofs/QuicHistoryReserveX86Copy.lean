import Proofs.QuicHistoryReserveX86Fetch

namespace Quic.HistoryReserve.X86_64

open X86

private def readWord (reg : GPR) (off : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.reg reg) (.mem { base := some .rsi, disp := off }), len⟩

private def writeWord (reg : GPR) (off : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.mem { base := some .rdi, disp := off }) (.reg reg), len⟩

/-- The six MOV encodings that transfer the three words of one entry. -/
def decodeCopy : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x06 :: _ => some (readWord .rax 0 3)
  | 0x48 :: 0x8b :: 0x56 :: 8 :: _ => some (readWord .rdx 8 4)
  | 0x4c :: 0x8b :: 0x46 :: 16 :: _ => some (readWord .r8 16 4)
  | 0x48 :: 0x89 :: 0x07 :: _ => some (writeWord .rax 0 3)
  | 0x48 :: 0x89 :: 0x57 :: 8 :: _ => some (writeWord .rdx 8 4)
  | 0x4c :: 0x89 :: 0x47 :: 16 :: _ => some (writeWord .r8 16 4)
  | _ => none

def copyInstructions : List Instr :=
  [readWord .rax 0 3, readWord .rdx 8 4, readWord .r8 16 4,
    writeWord .rax 0 3, writeWord .rdx 8 4, writeWord .r8 16 4]

def copyOffsets : List Nat := [348, 351, 355, 359, 362, 366]

theorem copy_instructions :
    copyOffsets.map (fun i => decodeCopy (Linked.x86Bytes.drop i)) =
      copyInstructions.map some := by decide +kernel

private theorem load (s : Cpu) (reg : GPR) (off : Val) (len : Nat)
    (running : s.ms = none) :
    step (readWord reg off len) s =
      (s.setReg .q reg (s.mem.readSize .q (s.regs.rsi + off))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [readWord, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Ea.addr, Ea.offset, Regs.get]

private theorem store (s : Cpu) (reg : GPR) (off : Val) (len : Nat)
    (running : s.ms = none) :
    step (writeWord reg off len) s =
      { s with
        mem := s.mem.writeSize .q (s.regs.rdi + off) (s.regs.get reg)
        rip := s.rip + BitVec.ofNat 64 len } := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [writeWord, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, full]

def copyMemory (m : Mem) (src dst : Val) : Mem :=
  (((m.writeSize .q dst (m.readSize .q src)).writeSize .q (dst + 8)
    (m.readSize .q (src + 8))).writeSize .q (dst + 16) (m.readSize .q (src + 16)))

/-- The complete entry is read before the first store. This proof does not
require the history source and destination ranges to be disjoint. -/
theorem copy_memory (s : Cpu) (running : s.ms = none) :
    ((copyInstructions.foldl (fun state instr => step instr state) s).mem) =
      copyMemory s.mem s.regs.rsi s.regs.rdi := by
  simp only [copyInstructions, List.foldl_cons, List.foldl_nil]
  rw [load s .rax 0 3 running,
    load _ .rdx 8 4 (by exact running),
    load _ .r8 16 4 (by exact running),
    store _ .rax 0 3 (by exact running),
    store _ .rdx 8 4 (by exact running),
    store _ .r8 16 4 (by exact running)]
  simp [copyMemory, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView]

private theorem writeN_frame (m : Mem) (base address value : Val) (n : Nat)
    (outside : ∀ i, i < n → address ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read address = m.read address := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have h0 : address ≠ base := by simpa using outside 0 (by omega)
    have hs : ∀ i, i < n → address ≠ (base + 1) + BitVec.ofNat 64 i := by
      intro i hi
      have h := outside (i + 1) (by omega)
      have eq : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_mod]
      rw [eq] at h
      have assoc : base + (BitVec.ofNat 64 i + 1) = base + 1 + BitVec.ofNat 64 i := by ac_rfl
      rwa [assoc] at h
    simp only [Mem.writeN]
    rw [ih _ _ _ hs, Mem.read_write_ne _ _ _ _ h0]

theorem copy_frame (m : Mem) (src dst addr : Val)
    (outside : ∀ i < 24, addr ≠ dst + BitVec.ofNat 64 i) :
    (copyMemory m src dst).read addr = m.read addr := by
  have outsidePart (k : Nat) (fit : k + 8 ≤ 24) :
      ∀ i < 8, addr ≠ dst + BitVec.ofNat 64 k + BitVec.ofNat 64 i := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside (k + i) (by omega)
  unfold copyMemory
  change (((m.writeN dst _ 8).writeN (dst + 8) _ 8).writeN (dst + 16) _ 8).read addr = _
  exact (writeN_frame _ _ _ _ 8 (outsidePart 16 (by decide))).trans
    ((writeN_frame _ _ _ _ 8 (outsidePart 8 (by decide))).trans
    (writeN_frame _ _ _ _ 8 (fun i hi => outside i (by omega))))

end Quic.HistoryReserve.X86_64
