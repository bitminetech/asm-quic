import Expected.QuicSetLossTimerRFCARM64Finish
import Proofs.QuicSetLossTimerRFCARM64LossStep
import Proofs.QuicCloseTimerARM64Prefix

import Proofs.QuicSetLossTimerRFCARM64Fetch

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.ARM64 (addr ptr ambient)
open Quic.CloseTimer.ARM64 (stableImage subApart write64_canRead write64_readOutside)

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem readPair (base : Word) (s : State) (off : Word) (a b : Reg)
    (alignment : s.spAligned = true) (lo : s.mem.canRead (s.sp + off) 8 = true)
    (hi : s.mem.canRead (s.sp + off + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false a b (.Offset .sp off)) s =
      ((s.writeReg64 a (s.mem.read64 (s.sp + off))).writeReg64 b
        (s.mem.read64 (s.sp + off + 8))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [alignment]
  change (if !(s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl

private theorem deallocate (base : Word) (s : State) (alignment : s.spAligned = true)
    (lo : s.mem.canRead s.sp 8 = true) (hi : s.mem.canRead (s.sp + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 80)) s =
      (((s.writeReg64 .sp (s.sp + 80)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
        (s.mem.read64 (s.sp + 8))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [alignment]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl

theorem finish_equal : FinishExpected := by
  intro base s entry
  let m := s.mem.write64 (timerWordAddress s) (ptr s 21)
  let read (off : Word) := s.mem.read64 (s.sp + off)
  let a := (s.setMem m).setPC (addr base 108)
  let b := (a.writeReg64 .x0 0).setPC (addr base 109)
  let c := ((b.writeReg64 (.gpr 21) (read 32)).writeReg64 (.gpr 22) (read 40)).setPC (addr base 110)
  let d := ((c.writeReg64 (.gpr 19) (read 16)).writeReg64 (.gpr 20) (read 24)).setPC (addr base 111)
  let e := (((d.writeReg64 .sp (s.sp + 80)).writeReg64 (.gpr 29) (read 0)).writeReg64
    .lr (read 8)).setPC (addr base 112)
  let t := e.setPC (read 8)
  have align : s.spAligned = true := by
    have mask : s.sp &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      change s.sp.toNat &&& (2 ^ 4 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact entry.stackAligned
    simp [State.spAligned, mask]
  have code : HasImage base m := stableImage entry.image entry.codeSeparate
  have slots (i : Fin 6) : m.canRead (s.sp + BitVec.ofNat 64 (8 * i)) 8 = true :=
    write64_canRead _ _ _ _ _ (entry.slotsReadable i)
  have readSaved (i : Fin 6) : m.read64 (s.sp + BitVec.ofNat 64 (8 * i)) =
      read (BitVec.ofNat 64 (8 * i)) := by
    apply write64_readOutside
    simpa only [BitVec.add_zero] using subApart entry.frameSeparate (i := 8 * i.val) (j := 0)
      (m := 8) (n := 8) (by have h := i.isLt; omega) (by decide)
  have noZero : m.canRead s.sp 8 = true := by simpa using slots 0
  have savedFp : m.read64 s.sp = read 0 := by simpa using readSaved 0
  refine ⟨t, ?_, rfl, rfl, entry.running, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · change Retired (program base) s
      [(addr base 107, [], [(timerWordAddress s, 8)]), (addr base 108, [], []),
       (addr base 109, [(s.sp + 32, 16)], []), (addr base 110, [(s.sp + 16, 16)], []),
       (addr base 111, [(s.sp, 16)], []), (addr base 112, [], [])] t
    refine fetchedAt ⟨107, by decide⟩ entry.image entry.running entry.pc
      (i := .str .X64 (.gpr 21) (.Offset (.gpr 19) 2304)) (by decide +kernel)
      (by simp [observe, Quic.PTOPeriod.ARM64.observe, entry.pc, timerWordAddress, lossTimerOffset, ptr]) (t := a) ?_ ?_
    · have h := Quic.Rd8.ARM64.wordStore base s 21 19 2304 entry.writable
      simpa [a, m, timerWordAddress, lossTimerOffset, ptr, addr, entry.pc, State.setMem, State.setPC,
        State.advancePC, BitVec.add_assoc] using h
    refine fetchedAt ⟨108, by decide⟩ code entry.running rfl
      (i := .moveWide .W64 .MOVZ .x0 0 0) (by decide +kernel) rfl (t := b) ?_ ?_
    · change (a.writeReg64 .x0 0).advancePC = b
      simp [a, b, State.writeReg64, State.writeReg, State.setPC, State.advancePC, addr, BitVec.add_assoc]
    refine fetchedAt ⟨109, by decide⟩ code entry.running rfl
      (i := .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) (by decide +kernel) rfl (t := c) ?_ ?_
    · have readable : b.mem.canRead (b.sp + 32 + 8) 8 = true := by
        change m.canRead (s.sp + 32 + 8) 8 = true
        rw [BitVec.add_assoc]
        exact slots 5
      rw [readPair base b 32 (.gpr 21) (.gpr 22) align (slots 4) readable, BitVec.add_assoc]
      change ((b.writeReg64 (.gpr 21) (m.read64 (s.sp + 32))).writeReg64 (.gpr 22)
        (m.read64 (s.sp + 40))).advancePC = c
      have low : m.read64 (s.sp + 32) = read 32 := readSaved 4
      have high : m.read64 (s.sp + 40) = read 40 := readSaved 5
      rw [low, high]
      simp [b, c, d, State.writeReg64, State.writeReg, State.setPC, State.advancePC, addr, BitVec.add_assoc]
    refine fetchedAt ⟨110, by decide⟩ code entry.running rfl
      (i := .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) (by decide +kernel) rfl (t := d) ?_ ?_
    · have readable : c.mem.canRead (c.sp + 16 + 8) 8 = true := by
        change m.canRead (s.sp + 16 + 8) 8 = true
        rw [BitVec.add_assoc]
        exact slots 3
      rw [readPair base c 16 (.gpr 19) (.gpr 20) align (slots 2) readable, BitVec.add_assoc]
      change ((c.writeReg64 (.gpr 19) (m.read64 (s.sp + 16))).writeReg64 (.gpr 20)
        (m.read64 (s.sp + 24))).advancePC = d
      have low : m.read64 (s.sp + 16) = read 16 := readSaved 2
      have high : m.read64 (s.sp + 24) = read 24 := readSaved 3
      rw [low, high]
      simp [b, c, d, State.writeReg64, State.writeReg, State.setPC, State.advancePC, addr, BitVec.add_assoc]
    refine fetchedAt ⟨111, by decide⟩ code entry.running rfl
      (i := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 80)) (by decide +kernel) rfl (t := e) ?_ ?_
    · rw [deallocate base d align noZero (slots 1)]
      change (((d.writeReg64 .sp (s.sp + 80)).writeReg64 (.gpr 29) (m.read64 s.sp)).writeReg64 .lr
        (m.read64 (s.sp + 8))).advancePC = e
      have high : m.read64 (s.sp + 8) = read 8 := readSaved 1
      rw [savedFp, high]
      simp [d, e, State.writeReg64, State.writeReg, State.setPC, State.advancePC, addr, BitVec.add_assoc]
    exact fetchedAt ⟨112, by decide⟩ code entry.running rfl
      (i := .ret .lr) (by decide +kernel) rfl rfl (.done _)
  · change read 0 = _
    simp [read]
  · intro i low high
    have different (j : BitVec 5) (outside : j.toNat < 23 ∨ 29 ≤ j.toNat) : i ≠ j := by
      intro eq
      subst i
      omega
    simp [ptr, t, e, d, c, b, a, State.setPC, State.setMem, State.writeReg64, State.writeReg,
      State.readReg64, RegFile.read, RegFile.write,
      different 0#5 (by decide), different 19#5 (by decide), different 20#5 (by decide),
      different 21#5 (by decide), different 22#5 (by decide), different 29#5 (by decide),
      different 30#5 (by decide)]

end Quic.SetLossTimer.RFC9002.ARM64
