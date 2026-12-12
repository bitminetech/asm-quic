import Proofs.QuicLowSRISCV64Subtract
import Proofs.QuicLowSRISCV64CompareSpec

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

noncomputable section
namespace Quic.LowS.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open EthLib.Base.ByteOrder

def subtractDigits (p : Public) : Nat → Bool → Bool × List UInt8
  | 0, c => (c, [])
  | i + 1, c =>
    let x := Comparison.order.table i
    let y := p.bytes.toList[i]!.toBitVec
    let prev := subtractDigits p i (byteBorrow x y c)
    (prev.1, prev.2 ++ [UInt8.ofBitVec ((byteDiff x y c).setWidth 8)])

theorem subtractDigits_length (p : Public) (n : Nat) (c : Bool) :
    (subtractDigits p n c).2.length = n := by
  induction n generalizing c with
  | zero => rfl
  | succ i ih => simp [subtractDigits, ih]

private theorem ofBE_snoc (xs : List UInt8) (x : UInt8) :
    ofBE (xs ++ [x]) = 256 * ofBE xs + x.toNat := by
  simp [ofBE_eq_foldl, List.foldl_append]

theorem subtractDigits_value (p : Public) (n : Nat) (hn : n ≤ 32) (c : Bool) :
    let r := subtractDigits p n c
    ofBE r.2 + ofBE (p.bytes.toList.take n) + c.toNat =
      ofBE (Comparison.order.tableList.take n) + 256 ^ n * r.1.toNat := by
  induction n generalizing c with
  | zero => simp [subtractDigits, ofBE_eq_foldl]
  | succ i ih =>
    have hi : i < 32 := by omega
    have hx : i < Comparison.order.tableList.length := by simpa [tableLength] using hi
    have hy : i < p.bytes.toList.length := by simpa using hi
    let x := Comparison.order.table i
    let y := p.bytes.toList[i]!.toBitVec
    let c' := byteBorrow x y c
    let r := subtractDigits p i c'
    have old := ih (by omega) c'
    change ofBE r.2 + ofBE (p.bytes.toList.take i) + c'.toNat =
      ofBE (Comparison.order.tableList.take i) + 256 ^ i * r.1.toNat at old
    have octet := byteDiff_identity x y c
    have X : Comparison.order.tableList[i]'hx = UInt8.ofBitVec x := by
      apply UInt8.eq_of_toBitVec_eq
      have row := tableAt Comparison.order i hi
      rw [getElem!_pos Comparison.order.tableList i hx] at row
      exact row
    have Y : p.bytes.toList[i]'hy = UInt8.ofBitVec y := by
      exact (getElem!_pos p.bytes.toList i hy).symm
    change ofBE (r.2 ++ [_]) + ofBE (p.bytes.toList.take (i + 1)) + c.toNat =
      ofBE (Comparison.order.tableList.take (i + 1)) + 256 ^ (i + 1) * r.1.toNat
    rw [List.take_succ_eq_append_getElem hy, List.take_succ_eq_append_getElem hx, X, Y]
    simp only [ofBE_snoc, UInt8.toNat_ofBitVec, Nat.pow_succ]
    rw [Nat.mul_comm (256 ^ i) 256, Nat.mul_assoc]
    change 256 * ofBE r.2 + ((byteDiff x y c).setWidth 8).toNat +
      (256 * ofBE (p.bytes.toList.take i) + y.toNat) + c.toNat =
      256 * ofBE (Comparison.order.tableList.take i) + x.toNat + 256 * (256 ^ i * r.1.toNat)
    change ((byteDiff x y c).setWidth 8).toNat + y.toNat + c.toNat = x.toNat + 256 * c'.toNat at octet
    omega

def machineByte (s : Guest) (t : RAMMachine) (a : Address) : BitVec 8 :=
  before {s with machine := t} a

theorem subtractRun {l s} (h : Loaded l s) (i : Nat) (hi : i < 32) {t : RAMMachine}
    (carry : Bool) (start : AtSubtract l s t i carry) :
    let r := subtractDigits (key l s) (i + 1) carry
    ∃ u, Executes (subtractTrace (key l s) (i + 1)) t u ∧
      u.regs.get? .PC = some (address l.actualEntry 180) ∧
      ProtectedFrame s.footprint s.machine u ∧
      (∀ j < i + 1,
        machineByte s u (address s.buffer j) = r.2[j]!.toBitVec) ∧
      (∀ a, (∀ j < i + 1, s.physicalAt a ≠ address (s.physicalAt s.buffer) j) →
        machineByte s u a = machineByte s t a) := by
  induction i generalizing t carry with
  | zero =>
    obtain ⟨u, run, mem, buf, frame, done⟩ := subtractRound h hi start
    let x := Comparison.order.table 0
    let y := before s (address s.buffer 0)
    let b := (byteDiff x y carry).setWidth 8
    have input := inputAtKey (l := l) (s := s) 0 hi
    refine ⟨u, ?_, ?_, frame, ?_, ?_⟩
    · simpa only [subtractTrace, List.append_nil] using run
    · simpa using done
    · intro j hj
      have eq : j = 0 := by omega
      subst j
      change (u.mem[(s.physicalAt (address s.buffer 0)).toNat]?).getD 0 = _
      rw [mem, h.physicalBuffer 0 hi, patchRAM_at]
      change b = _
      simp only [subtractDigits, input]
      rfl
    · intro a away
      change (u.mem[(s.physicalAt a).toNat]?).getD 0 = _
      rw [mem, patchRAM_outside]
      · rfl
      · exact fun he => away 0 (by decide) (BitVec.eq_of_toNat_eq he)
  | succ i ih =>
    let j := i + 1
    let x := Comparison.order.table j
    let y := before s (address s.buffer j)
    let b := (byteDiff x y carry).setWidth 8
    let next := byteBorrow x y carry
    have input := inputAtKey (l := l) (s := s) j hi
    obtain ⟨v, run, mem, buf, frame, more⟩ := subtractRound h hi start
    have subsequent : AtSubtract l s v i next := by
      rw [if_pos (Nat.zero_lt_succ i)] at more
      exact more
    obtain ⟨u, rest, pc, f, reads, other⟩ := ih (by omega) next subsequent
    refine ⟨u, run.append rest, pc, f, ?_, ?_⟩
    · intro k hk
      have out : (subtractDigits (key l s) (j + 1) carry).2 =
          (subtractDigits (key l s) j next).2 ++ [UInt8.ofBitVec b] := by
        simp only [subtractDigits, x, y, b, next, input]
      by_cases low : k < j
      · have old := reads k low
        have len : k < (subtractDigits (key l s) j next).2.length := by
          rw [subtractDigits_length]
          exact low
        have large : k < ((subtractDigits (key l s) j next).2 ++ [UInt8.ofBitVec b]).length := by
          simp [subtractDigits_length]
          omega
        rw [out, getElem!_pos ((subtractDigits (key l s) j next).2 ++ [UInt8.ofBitVec b]) k large,
          List.getElem_append_left len, ← getElem!_pos (subtractDigits (key l s) j next).2 k len]
        exact old
      · have eq : k = j := by omega
        subst k
        rw [other]
        · change (v.mem[(s.physicalAt (address s.buffer j)).toNat]?).getD 0 = _
          rw [mem, h.physicalBuffer j hi, patchRAM_at]
          change b = _
          rw [out]
          have len : (subtractDigits (key l s) j next).2.length = j := subtractDigits_length _ _ _
          have large : j < ((subtractDigits (key l s) j next).2 ++ [UInt8.ofBitVec b]).length := by
            simp [len]
          rw [getElem!_pos ((subtractDigits (key l s) j next).2 ++ [UInt8.ofBitVec b]) j large,
            List.getElem_append_right (Nat.le_of_eq len)]
          simp [len]
        · intro k low
          exact fun he => physicalDifferent h j k hi (by omega) (by omega) (congrArg BitVec.toNat he)
    · intro a away
      rw [other a (fun k hk => away k (by omega))]
      change (v.mem[(s.physicalAt a).toNat]?).getD 0 = _
      rw [mem, patchRAM_outside]
      · rfl
      · exact fun he => away j (by omega) (BitVec.eq_of_toNat_eq he)

end Quic.LowS.RISCV64
