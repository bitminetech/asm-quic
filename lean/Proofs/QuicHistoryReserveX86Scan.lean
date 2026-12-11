import Proofs.QuicHistoryReserveX86Fetch

namespace Quic.HistoryReserve.X86_64

open X86

private def loadSource : Instr := ⟨.mov .q (.reg .rax)
  (.mem { base := some .rsp, disp := 16 }), 5⟩
private def compareTime : Instr := ⟨.bin .cmp .q
  (.mem { base := some .rax, disp := 8 }) (.reg .rdx), 4⟩
private def afterCutoff : Instr := ⟨.jcc .a 13, 2⟩

def decodeCutoff : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x44 :: 0x24 :: 0x10 :: _ => some loadSource
  | 0x48 :: 0x39 :: 0x50 :: 0x08 :: _ => some compareTime
  | 0x77 :: 0x0d :: _ => some afterCutoff
  | _ => none

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

private theorem carry (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval]

private theorem zero (a b : Val) (f : Flags) :
    (Flags.sub .q a b f).zf = (a == b) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, allOnes]
  have h : a - b = 0#64 ↔ a = b := by
    rw [BitVec.toNat_eq (x := a-b), BitVec.toNat_eq (x := a), BitVec.toNat_sub]
    change (2^64 - b.toNat + a.toNat) % 2^64 = 0 ↔ a.toNat = b.toNat
    have ha := a.isLt
    have hb := b.isLt
    omega
  apply Bool.eq_iff_iff.mpr
  simpa using h

private theorem branchCondition (a b : Val) (f : Flags) :
    Cc.a.eval (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  simp only [Cc.eval, carry, zero]
  by_cases lt : a.toNat < b.toNat
  · simp [lt, show ¬ b.toNat < a.toNat by omega]
  · by_cases eq : a = b
    · simp [eq]
    · have ne : a.toNat ≠ b.toNat := fun e => eq (BitVec.eq_of_toNat_eq e)
      simp [lt, eq, show b.toNat < a.toNat by omega]

private def stagedSource (s : Cpu) : Cpu :=
  (s.setReg .q .rax (s.mem.readSize .q (s.regs.rsp + 16))).setRip (s.rip + 5)

private def stagedCompare (s : Cpu) : Cpu :=
  (s.setFlags (Flags.sub .q (s.mem.readSize .q (s.regs.rax + 8)) s.regs.rdx s.flags)).setRip
    (s.rip + 4)

theorem cutoff_decode (m : Mem) (base : Val) (image : memoryImage base m = Linked.x86Bytes) :
    decodeCutoff ((memoryImage base m).drop 223) = some loadSource ∧
    decodeCutoff ((memoryImage base m).drop 228) = some compareTime ∧
    decodeCutoff ((memoryImage base m).drop 232) = some afterCutoff := by
  rw [image]
  decide +kernel

private theorem sourceEffect (s : Cpu) (running : s.ms = none) :
    step loadSource s = stagedSource s := by
  simp [loadSource, stagedSource, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Ea.addr, Ea.offset, Regs.get]

private theorem compareEffect (s : Cpu) (running : s.ms = none) :
    step compareTime s = stagedCompare s := by
  simp [compareTime, stagedCompare, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr,
    Ea.offset, Regs.get, Value.trunc, Size.mask, allOnes]

theorem cutoff_choice (s : Cpu) (running : s.ms = none) (base : Val)
    (pc : s.rip = base + 223) (validJump : canonical (base + 247) = true) :
    let source := s.mem.readSize .q (s.regs.rsp + 16)
    let time := s.mem.readSize .q (source + 8)
    let out := step afterCutoff (step compareTime (step loadSource s))
    out.mem = s.mem ∧
      out.rip = if s.regs.rdx.toNat < time.toNat then base + 247 else base + 234 := by
  dsimp only
  rw [sourceEffect s running, compareEffect (stagedSource s) running]
  let cmp := stagedCompare (stagedSource s)
  have branchPC : cmp.rip = base + 232 := by
    change s.rip + 5 + 4 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have fallthrough : cmp.rip + 2 = base + 234 := by
    rw [branchPC, BitVec.add_assoc]
    rfl
  have branch :
      step afterCutoff cmp =
        cmp.setRip (if Cc.a.eval cmp.flags then base + 247 else base + 234) := by
    change step ⟨.jcc .a 13, 2⟩ cmp = _
    have live : cmp.ms = none := running
    have relation : base + 234#64 + 13#64 = base + 247#64 := by
      rw [BitVec.add_assoc]
      rfl
    have fallthrough' : cmp.rip + 2#64 = base + 234 := fallthrough
    have valid : canonical (base + 247#64) = true := validJump
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, fallthrough', relation,
      valid, Cpu.setRip]
    split <;> rfl
  change (step afterCutoff cmp).mem = s.mem ∧ _
  rw [branch]
  refine ⟨rfl, ?_⟩
  change (if Cc.a.eval cmp.flags then base + 247 else base + 234) = _
  simp [cmp, stagedSource, stagedCompare, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.set, Value.writeView, branchCondition]

end Quic.HistoryReserve.X86_64
