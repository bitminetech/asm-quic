import Proofs.QuicHeapAllocX86Entry

namespace Quic.HeapAlloc.X86_64
open X86 Registered

set_option linter.unusedSimpArgs false

def compare (s : Cpu) (lhs rhs pc : Val) : Cpu :=
  {s with flags := Flags.sub .q lhs rhs s.flags, rip := pc}

theorem conditionA (a b : Val) (old : Flags) :
    Cc.eval .a (Flags.sub .q a b old) = decide (b.toNat < a.toNat) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  have carry : (Flags.sub .q a b old).cf = decide (a.toNat < b.toNat) := by
    simp [Flags.sub, Flags.subCF, Value.uval]
  have zero : (Flags.sub .q a b old).zf = decide (a = b) := by
    simp only [Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, Value.trunc, Size.mask, mask]
    change (((a - b) &&& 18446744073709551615#64) &&& 18446744073709551615#64 == 0) = _
    rw [mask, mask]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    bv_omega
  change (!(Flags.sub .q a b old).cf && !(Flags.sub .q a b old).zf) = _
  rw [carry, zero]
  by_cases same : a = b
  · subst b
    simp
  · have unequal : a.toNat ≠ b.toNat := fun eq => same (BitVec.eq_of_toNat_eq eq)
    by_cases below : a.toNat < b.toNat
    · simp [below, show ¬b.toNat < a.toNat by omega]
    · simp [below, same, show b.toNat < a.toNat by omega]

theorem effectCmp (s : Cpu) (left right : GPR) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg left) (.reg right), 3⟩ s =
      compare s (s.regs.get left) (s.regs.get right) (s.rip + 3) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [compare, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, mask]

theorem effectSkip (s : Cpu) (cc : Cc) (disp : Val) (len : Nat) (live : s.ms = none)
    (test : cc.eval s.flags = false) :
    step ⟨.jcc cc disp, len⟩ s = {s with rip := s.rip + BitVec.ofNat 64 len} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRip]

theorem effectTake (s : Cpu) (cc : Cc) (disp : Val) (len : Nat) (live : s.ms = none)
    (test : cc.eval s.flags = true)
    (target : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    step ⟨.jcc cc disp, len⟩ s = {s with rip := s.rip + BitVec.ofNat 64 len + disp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, test, Cpu.setRipChecked, target]


def guarded (base : Val) (s : Cpu) (large : Bool) : Cpu :=
  {compare s s.regs.rsi s.regs.rax (addr base 17) with
    rip := addr base (if large then 218 else 23)}

theorem check_large {base : Val} {s : Cpu} (img : HasImage base s.mem)
    (live : s.ms = none) (pc : s.rip = addr base 14)
    (canon : canonical (addr base 218) = true) :
    Steps base [⟨addr base 14, 3, none⟩, ⟨addr base 17, 6, none⟩] s
      (guarded base s (decide (s.regs.rax.toNat < s.regs.rsi.toNat))) := by
  let mid := compare s s.regs.rsi s.regs.rax (addr base 17)
  change Steps base [observe base 14 s, observe base 17 mid] s _
  refine nextAt 14 ⟨.bin .cmp .q (.reg .rsi) (.reg .rax), 3⟩
    (by decide) img live pc (by decide) (by decide +kernel) (u := mid) ?_ ?_
  · rw [effectCmp _ _ _ live, pc]
    exact congrArg (compare s s.regs.rsi s.regs.rax) (addr_add base 14 3)
  have cond : Cc.eval .a mid.flags = decide (s.regs.rax.toNat < s.regs.rsi.toNat) :=
    conditionA _ _ _
  refine nextAt 17 ⟨.jcc .a 195, 6⟩ (by decide) img live rfl (by decide)
    (by decide +kernel) ?_ (.nil _)
  by_cases h : s.regs.rax.toNat < s.regs.rsi.toNat
  · have target : mid.rip + BitVec.ofNat 64 6 + (195 : Val) = addr base 218 := by
      change addr base 17 + BitVec.ofNat 64 6 + BitVec.ofNat 64 195 = _
      rw [addr_add, addr_add]
    rw [effectTake mid .a 195 6 live (by simpa [h] using cond) (by rwa [target]), target]
    simp [guarded, mid, h]
  · rw [effectSkip mid .a 195 6 live (by simpa [h] using cond)]
    unfold guarded
    simp only [decide_eq_false h, Bool.false_eq_true, if_false]
    change {mid with rip := addr base 17 + BitVec.ofNat 64 6} = _
    rw [addr_add]

end Quic.HeapAlloc.X86_64
