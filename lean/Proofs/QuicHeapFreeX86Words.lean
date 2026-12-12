import Proofs.QuicHeapFreeX86Zero
import Proofs.QuicHeapFreeReference

namespace Quic.HeapFree.X86_64

open X86 Quic.Baseline Registered
open Quic.HeapAlloc (blockBytes)

theorem word_nat {v : Val} {n : Nat} (eq : v.toNat = n) : v = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← eq, Nat.mod_eq_of_lt v.isLt]

theorem subtract_word {a b : Nat} (lower : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a-b) := by
  have eq : a-b+b = a := Nat.sub_add_cancel lower
  have eq' := congrArg (BitVec.ofNat 64) eq
  rw [BitVec.ofNat_add] at eq'
  bv_omega

theorem comparison_carry (s : Cpu) (a b : Val) :
    (cmp s .q a b).flags.cf = decide (a.toNat < b.toNat) := by
  simp [cmp, Flags.sub, Flags.subCF, Value.uval]

theorem comparison_zero (s : Cpu) (a b : Val) :
    (cmp s .q a b).flags.zf = decide (a = b) := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [cmp, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, Value.trunc, Size.mask]
  change (((a-b) &&& 18446744073709551615#64) &&& 18446744073709551615#64 == 0#64) = _
  rw [mask, mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

theorem comparison_zero32 (s : Cpu) (v : Val) :
    (cmp s .d v 0).flags.zf = decide (Value.trunc .d v = 0) := by
  simp [cmp, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, Value.trunc, Size.mask, BitVec.and_assoc,
    BitVec.and_self]
  by_cases eq : Value.trunc .d v = 0
  · have mask : v &&& 4294967295#64 = 0#64 := eq
    simp [mask]
  · have nonzero : v &&& 4294967295#64 ≠ 0#64 := eq
    simp [nonzero]

private theorem scan_powers : ∀ order : Fin 64,
    Value.bitScanForward .q (BitVec.ofNat 64 (blockBytes order.val)) = order.val ∧
    Value.isZero .q (BitVec.ofNat 64 (blockBytes order.val)) = false := by decide +kernel

set_option maxHeartbeats 500000 in
theorem scan_word (s : Cpu) (pc : Val) (order : Nat) (ok : order < 64) :
    let t := bitScanStep false .q .r10 (BitVec.ofNat 64 (blockBytes order)) pc s
    t.regs = s.regs.set .r10 (BitVec.ofNat 64 order) ∧ t.mem = s.mem ∧ t.rip = pc := by
  dsimp only
  have h := scan_powers ⟨order, ok⟩
  change Value.bitScanForward .q (BitVec.ofNat 64 (blockBytes order)) = order ∧
    Value.isZero .q (BitVec.ofNat 64 (blockBytes order)) = false at h
  unfold bitScanStep
  dsimp only [Cpu.undefBit]
  rw [h.2]
  simp only [Bool.false_eq_true, if_false]
  rw [h.1]
  exact ⟨rfl, rfl, rfl⟩

private theorem count_word : ∀ order : Fin 64,
    Flags.shiftCount .q ((BitVec.ofNat 64 order.val).setWidth 8) = order.val := by decide +kernel

theorem shift_word (s : Cpu) (order : Nat) (ok : order < 64)
    (count : s.regs.rcx = BitVec.ofNat 64 order) (one : s.regs.rax = 1) :
    (shift s).regs = s.regs.set .rax (BitVec.ofNat 64 (blockBytes order)) ∧ (shift s).mem = s.mem := by
  have h := count_word ⟨order, ok⟩
  change Flags.shiftCount .q ((BitVec.ofNat 64 order).setWidth 8) = order at h
  unfold shift
  simp only [count, h, one, write]
  have power : (1 : Val) <<< order = BitVec.ofNat 64 (blockBytes order) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, blockBytes]
  split <;> refine ⟨?_, rfl⟩
  all_goals exact congrArg (s.regs.set .rax) power

theorem xor_word (a b : Nat) :
    BitVec.ofNat 64 a ^^^ BitVec.ofNat 64 b = BitVec.ofNat 64 (a ^^^ b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_xor]

end Quic.HeapFree.X86_64
