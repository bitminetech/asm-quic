import Proofs.QuicCidPutRISCV64Memory

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
namespace Quic.CidPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Copy (address Inside)
open Quic.Copy.RISCV64 (scalar)
open Quic.Put24.Contract (Load)

theorem countLoad {l : Load .linuxRV} {s : Input} (h : Entry l s) :
    Executes (key l s) [Contract.Access.mk l.actualEntry 4 (some (s.countPointer,8)) none] s.state
      (setRegPC s.state (address l.actualEntry 2) .x13 (countWord s)) := by
  let staged := put s.state .nextPC (address l.actualEntry 2)
  have stable : Stable s s.state := ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
  have atPC : s.state.regs.get? .PC = some (address l.actualEntry 0) := by
    simpa [address] using h.atPC
  have pointer : staged.regs.get? .x11 = some s.countPointer :=
    (read_put_other s.state .nextPC .x11 (address l.actualEntry 2) (by decide)).trans h.atCount
  have rx : (rX_bits (.Regidx 11)).run staged = .ok s.countPointer staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ pointer]
  have read := wordRead _ rx (h.countRead _ (stablePut stable .nextPC _ (by decide))) h.geometry.countAligned
  have ran := loadWordEffect staged (.Regidx 11) (.Regidx 13) (countWord s) _ read rfl
  refine executeAt h stable atPC (by decide) rfl ran
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)) ?_
  have offset := offsetAt l.actualEntry 0 (by decide)
  simp only [observe, key, offset, h.atCount]
  simp [fetchWidth, address, show sign_extend (m := 64) (0#12) = 0#64 by rfl]

def wordOffset (i : Nat) : Nat := [2, 4, 8, 12, 16][i]!

def wordValue (s : Input) (i : Nat) : Address := if i = 0 then countWord s else 0

def wordStage (l : Load .linuxRV) (s : Input) (now : RAMMachine) (i : Nat) : RAMMachine :=
  let next := address l.actualEntry (wordOffset (i+1))
  put (patchWord (put now .nextPC next) (s.physicalAt (address s.dst (8 * i))) (wordValue s i)) .PC next

theorem storeStable {l : Load .linuxRV} {s : Input} (h : Entry l s) {now : RAMMachine}
    (stable : Stable s now) (i : Nat) (hi : i < 4) : Stable s (wordStage l s now i) :=
  stablePut (stablePatchWord h (stablePut stable .nextPC _ (by decide)) _ (by omega) _) .PC _ (by decide)

theorem wordStageReg {l : Load .linuxRV} {s : Input} {now : RAMMachine}
    (i : Nat) (reg : Register) (notPC : reg ≠ .PC) (notNext : reg ≠ .nextPC) :
    (wordStage l s now i).regs.get? reg = now.regs.get? reg := by
  simp [wordStage, read_put_other, notPC, notNext, patchRegs]

theorem wordAligned {l : Load .linuxRV} {s : Input} (h : Entry l s) (i : Nat) (hi : i < 4) :
    (address s.dst (8 * i)).toNat % 8 = 0 := by
  have fit : s.dst.toNat + 32 ≤ 2^64 := h.geometry.dstValid
  have aligned : s.dst.toNat % 8 = 0 := h.geometry.dstAligned
  rw [Quic.Copy.address_toNat _ _ (by omega)]
  omega

theorem storeWord {l : Load .linuxRV} {s : Input} (h : Entry l s) {now : RAMMachine}
    (stable : Stable s now) (i : Nat) (hi : i < 4)
    (atPC : now.regs.get? .PC = some (address l.actualEntry (wordOffset i)))
    (dst : now.regs.get? .x12 = some s.dst) (count : now.regs.get? .x13 = some (countWord s)) :
    Executes (key l s) [event (key l s) (wordOffset i) none (some (address s.dst (8 * i),8))]
      now (wordStage l s now i) := by
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases indices with rfl | rfl | rfl | rfl
  · let staged := put now .nextPC (address l.actualEntry 4)
    have d : staged.regs.get? .x12 = some s.dst := (read_put_other _ _ _ _ (by decide)).trans dst
    have rx : (rX_bits (.Regidx 12)).run staged = .ok s.dst staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ d]
    have data : (rX_bits (.Regidx 13)).run staged = .ok (wordValue s 0) staged := by
      have c : staged.regs.get? .x13 = some (countWord s) := (read_put_other _ _ _ _ (by decide)).trans count
      simp [wordValue, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ c]
    have grant := h.wordWrite staged 0 (stablePut stable .nextPC _ (by decide)) (by decide)
    have aligned := wordAligned h 0 (by decide)
    have a : s.dst + sign_extend (m := 64) (0#12) = address s.dst (8 * 0) := rfl
    have effect := storeWordEffect staged (.Regidx 13) (.Regidx 12) (0#12) _ _ _ rx data
      (by rw [a]; exact grant) (by rw [a]; exact aligned)
    refine executeAt h stable atPC (by decide) rfl effect ?_ ?_
    · rw [patchRegs]
      exact read_put _ _ _
    · have o : (address l.actualEntry (wordOffset 0) - (key l s).entry).toNat = 2 := offsetAt _ _ (by decide)
      unfold observe
      rw [o]
      simp [event, wordOffset, key, dst, a]
  · let staged := put now .nextPC (address l.actualEntry 8)
    have d : staged.regs.get? .x12 = some s.dst := (read_put_other _ _ _ _ (by decide)).trans dst
    have rx : (rX_bits (.Regidx 12)).run staged = .ok s.dst staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ d]
    have data : (rX_bits (.Regidx 0)).run staged = .ok (wordValue s 1) staged := rfl
    have grant := h.wordWrite staged 1 (stablePut stable .nextPC _ (by decide)) (by decide)
    have aligned := wordAligned h 1 (by decide)
    have a : s.dst + sign_extend (m := 64) (8#12) = address s.dst (8 * 1) := rfl
    have effect := storeWordEffect staged (.Regidx 0) (.Regidx 12) (8#12) _ _ _ rx data
      (by rw [a]; exact grant) (by rw [a]; exact aligned)
    refine executeAt h stable atPC (by decide) rfl effect ?_ ?_
    · rw [patchRegs]
      exact read_put _ _ _
    · have o : (address l.actualEntry (wordOffset 1) - (key l s).entry).toNat = 4 := offsetAt _ _ (by decide)
      unfold observe
      rw [o]
      simp [event, wordOffset, key, dst, a]
  · let staged := put now .nextPC (address l.actualEntry 12)
    have d : staged.regs.get? .x12 = some s.dst := (read_put_other _ _ _ _ (by decide)).trans dst
    have rx : (rX_bits (.Regidx 12)).run staged = .ok s.dst staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ d]
    have data : (rX_bits (.Regidx 0)).run staged = .ok (wordValue s 2) staged := rfl
    have grant := h.wordWrite staged 2 (stablePut stable .nextPC _ (by decide)) (by decide)
    have aligned := wordAligned h 2 (by decide)
    have a : s.dst + sign_extend (m := 64) (16#12) = address s.dst (8 * 2) := rfl
    have effect := storeWordEffect staged (.Regidx 0) (.Regidx 12) (16#12) _ _ _ rx data
      (by rw [a]; exact grant) (by rw [a]; exact aligned)
    refine executeAt h stable atPC (by decide) rfl effect ?_ ?_
    · rw [patchRegs]
      exact read_put _ _ _
    · have o : (address l.actualEntry (wordOffset 2) - (key l s).entry).toNat = 8 := offsetAt _ _ (by decide)
      unfold observe
      rw [o]
      simp [event, wordOffset, key, dst, a]
  · let staged := put now .nextPC (address l.actualEntry 16)
    have d : staged.regs.get? .x12 = some s.dst := (read_put_other _ _ _ _ (by decide)).trans dst
    have rx : (rX_bits (.Regidx 12)).run staged = .ok s.dst staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ d]
    have data : (rX_bits (.Regidx 0)).run staged = .ok (wordValue s 3) staged := rfl
    have grant := h.wordWrite staged 3 (stablePut stable .nextPC _ (by decide)) (by decide)
    have aligned := wordAligned h 3 (by decide)
    have a : s.dst + sign_extend (m := 64) (24#12) = address s.dst (8 * 3) := rfl
    have effect := storeWordEffect staged (.Regidx 0) (.Regidx 12) (24#12) _ _ _ rx data
      (by rw [a]; exact grant) (by rw [a]; exact aligned)
    refine executeAt h stable atPC (by decide) rfl effect ?_ ?_
    · rw [patchRegs]
      exact read_put _ _ _
    · have o : (address l.actualEntry (wordOffset 3) - (key l s).entry).toNat = 12 := offsetAt _ _ (by decide)
      unfold observe
      rw [o]
      simp [event, wordOffset, key, dst, a]

def setupWords (l : Load .linuxRV) (s : Input) : Nat → RAMMachine
  | 0 => setRegPC s.state (address l.actualEntry 2) .x13 (countWord s)
  | n + 1 => wordStage l s (setupWords l s n) n

def setupFinal (l : Load .linuxRV) (s : Input) : RAMMachine :=
  setRegPC (setupWords l s 4) (address l.actualEntry 18) .x12 (address s.dst 8)

theorem setupFacts {l : Load .linuxRV} {s : Input} (h : Entry l s) (n : Nat) (bound : n ≤ 4) :
    Stable s (setupWords l s n) ∧
    (setupWords l s n).regs.get? .PC = some (address l.actualEntry (wordOffset n)) ∧
    (setupWords l s n).regs.get? .x12 = some s.dst ∧
    (setupWords l s n).regs.get? .x13 = some (countWord s) ∧
    (setupWords l s n).regs.get? .x10 = some s.src := by
  induction n with
  | zero =>
    have stable : Stable s s.state := ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ => rfl⟩
    exact ⟨stableRegPC stable _ .x13 _ (by decide), read_put _ _ _,
      by simpa [setupWords, setRegPC, read_put_other,
        show Register.x12 ≠ .PC by decide, show Register.x12 ≠ .nextPC by decide,
        show Register.x12 ≠ .x13 by decide] using h.atDst,
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
      by simpa [setupWords, setRegPC, read_put_other,
        show Register.x10 ≠ .PC by decide, show Register.x10 ≠ .nextPC by decide,
        show Register.x10 ≠ .x13 by decide] using h.atSrc⟩
  | succ n ih =>
    obtain ⟨stable, pc, dst, count, src⟩ := ih (by omega)
    exact ⟨storeStable h stable n (by omega), read_put _ _ _,
      (wordStageReg n .x12 (by decide) (by decide)).trans dst,
      (wordStageReg n .x13 (by decide) (by decide)).trans count,
      (wordStageReg n .x10 (by decide) (by decide)).trans src⟩

theorem setupRun {l : Load .linuxRV} {s : Input} (h : Entry l s) :
    Executes (key l s) (setupTrace (key l s)) s.state (setupFinal l s) := by
  have f0 := setupFacts h 0 (by decide)
  have f1 := setupFacts h 1 (by decide)
  have f2 := setupFacts h 2 (by decide)
  have f3 := setupFacts h 3 (by decide)
  have f4 := setupFacts h 4 (by decide)
  have run := followedBy (countLoad h)
    (followedBy (storeWord h f0.1 0 (by decide) f0.2.1 f0.2.2.1 f0.2.2.2.1)
      (followedBy (storeWord h f1.1 1 (by decide) f1.2.1 f1.2.2.1 f1.2.2.2.1)
        (followedBy (storeWord h f2.1 2 (by decide) f2.2.1 f2.2.2.1 f2.2.2.2.1)
          (followedBy (storeWord h f3.1 3 (by decide) f3.2.1 f3.2.2.1 f3.2.2.2.1)
            (advance h f4.1 16 .x12 s.dst (.inl ⟨rfl, rfl⟩) rfl f4.2.1 f4.2.2.1)))))
  simpa [setupTrace, key, wordOffset, event, address, fetchWidth] using run

theorem initializedByte {l : Load .linuxRV} {s : Input} (h : Entry l s)
    (words i : Nat) (bound : words ≤ 4) (hi : i < words * 8) :
    view (setupWords l s words) s.physicalAt (address s.dst i) =
      if i < 8 then ((countWord s >>> (8 * i)).setWidth 8) else 0 := by
  induction words with
  | zero => omega
  | succ words ih =>
    have fit : s.dst.toNat + 32 ≤ 2^64 := h.geometry.dstValid
    by_cases old : i < words * 8
    · unfold setupWords wordStage
      change view (patchWord (put (setupWords l s words) .nextPC _) _ _) _ _ = _
      rw [wordViewFrame h]
      · exact ih (by omega) old
      · omega
      · intro j hj same
        rw [Nat.mul_comm 8 words] at same
        have x := Quic.Copy.address_toNat s.dst i (by omega)
        have y := Quic.Copy.address_toNat s.dst (words * 8 + j) (by omega)
        have e := congrArg BitVec.toNat same
        omega
    · have jsmall : i - words * 8 < 8 := by omega
      have idx : 8 * words + (i - words * 8) = i := by omega
      have within : 8 * words + (i - words * 8) < 32 := by omega
      unfold setupWords wordStage
      change view (patchWord (put (setupWords l s words) .nextPC _) _ _) _ _ = _
      conv => lhs; rw [← idx]
      rw [wordViewAt h _ _ _ jsmall within]
      by_cases wordZero : words = 0
      · subst words
        simp [wordValue, show i < 8 by omega]
      · have large : ¬ i < 8 := by omega
        simp [wordValue, wordZero, large]

end Quic.CidPut.RISCV64
