import Proofs.QuicSigalgsOkRISCV64Paths

set_option maxHeartbeats 10000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.SigalgsOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

theorem patchMemory (t u : RAMMachine) (p v : Address) (mem : t.mem = u.mem) :
    (patchWord t p v).mem = (patchWord u p v).mem := by
  unfold patchWord
  generalize List.range 8 = xs
  induction xs generalizing t u with
  | nil => exact mem
  | cons i rest ih =>
    apply ih
    simp [patchRAM, mem]

private theorem patchRegisters (t : RAMMachine) (p v : Address) :
    (patchWord t p v).regs = t.regs := by
  unfold patchWord
  generalize List.range 8 = xs
  induction xs generalizing t with
  | nil => rfl
  | cons i rest ih => exact ih _

structure Finished (l : Load .linuxRV) (s : Guest) (start last : RAMMachine)
    (events : List Access) (value : Address) : Prop where
  run : Executes events start last
  ret : last.regs.get? .PC = some (callReturn l)
  status : last.regs.get? .x10 = some 0
  frame : ProtectedFrame s.footprint s.machine last
  mem : last.mem = (patchWord s.machine (s.physicalAt s.output) value).mem
  kept : RetainsRegs start last

theorem Finished.prepend {l s initial start last head tail value}
    (p : Prefix s initial start head) (r : Finished l s start last tail value) :
    Finished l s initial last (head ++ tail) value :=
  ⟨p.run.append r.run, r.ret, r.status, r.frame, r.mem, fun reg h => r.kept reg (p.kept reg h)⟩

theorem finish {l s} (h : Loaded l s) (initial : RAMMachine)
    (fr : ProtectedFrame s.footprint s.machine initial) (mem : initial.mem = s.machine.mem)
    (pc : initial.regs.get? .PC = some (address l.actualEntry 72))
    (out : initial.regs.get? .x12 = some s.output)
    (value : Address) (result : initial.regs.get? .x17 = some value) :
    ∃ last, Finished l s initial last (store (key l s)) value := by
  let dst := address l.actualEntry 76
  let q := put initial .nextPC dst
  let t76 := put (patchWord q (s.physicalAt s.output) value) .PC dst
  let t78 := advance t76 .x10 0 (address l.actualEntry 78)
  let t := setPCs t78 (callReturn l)
  have r76 := stepStore h value fr pc out result
  have f76 : ProtectedFrame s.footprint s.machine t76 := by
    apply frame_trans fr
    apply frame_trans (frame_put s.footprint initial .nextPC dst (by simp [ScratchRegister]))
    apply frame_trans (frame_patchWord s.footprint q (s.physicalAt s.output) value h.outputUnprotected)
    exact frame_put _ _ _ _ (by simp [ScratchRegister])
  have pc76 : t76.regs.get? .PC = some dst := read_put _ _ _
  have r78 : Executes [event (key l s) 76] t76 t78 :=
    stepAdd h .success rfl f76 pc76 0 rfl
  have f78 := frame_trans f76 (frameAdvance s.footprint t76 .x10 0 (address l.actualEntry 78)
    (by simp [ScratchRegister]))
  have endRun := stepReturn h rfl f78 (atAdvance t76 .x10 0 _)
  refine ⟨t, r76.append (r78.append endRun), atSetPCs _ _, ?_,
    frame_trans f78 (frameSetPCs _ _ _), ?_, ?_⟩
  · simp [t, t78, advance, setPCs, put, Std.ExtDHashMap.get?_insert]
  · change (patchWord q (s.physicalAt s.output) value).mem = _
    exact patchMemory _ _ _ _ mem
  · have a : RetainsRegs initial t76 :=
      (((RetainsRegs.refl initial).set .nextPC dst).wordStore (s.physicalAt s.output) value).set .PC dst
    have b : RetainsRegs initial t78 :=
      ((a.set .nextPC (address l.actualEntry 78)).set .x10 0).set .PC (address l.actualEntry 78)
    exact (b.set .nextPC (callReturn l)).set .PC (callReturn l)

theorem byteEq (a : BitVec 8) (b : Nat) (hb : b < 256) :
    (a.zeroExtend 64 = BitVec.ofNat 64 b) ↔ UInt8.ofBitVec a = UInt8.ofNat b := by
  have ha := a.isLt
  rw [← BitVec.toNat_inj]
  constructor
  · intro he
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    change a.toNat = (BitVec.ofNat 8 b).toNat
    simpa [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (show b < 2^64 by omega), Nat.mod_eq_of_lt hb] using he
  · intro he
    have heq := congrArg UInt8.toNat he
    change a.toNat = (BitVec.ofNat 8 b).toNat at heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at heq
    simpa [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a.toNat < 2^64 by omega),
      Nat.mod_eq_of_lt (show b < 2^64 by omega)] using heq


def scanHead (p : Public) (k : Nat) (hi lo : UInt8) : List Access :=
  [event p 42, readAt p 44 (k+2), readAt p 48 (k+2+1), event p 52, event p 54] ++
    (if hi = 4 then events p [58, 60] else []) ++
    (if hi = 4 ∧ lo = 3 then [event p 70] else events p [64, 66])

theorem scanPair {l s} (h : Loaded l s) (initial : RAMMachine) (k n : Nat)
    (start : ScanStart l s initial k (n+2)) (fit : k+2+1 < s.count)
    (bound : n+2 ≤ 65533) :
    let a := before s (address s.span (k+2))
    let b := before s (address s.span (k+2+1))
    let hi := UInt8.ofBitVec a
    let lo := UInt8.ofBitVec b
    ∃ t, Prefix s initial t (scanHead (key l s) k hi lo) ∧
      t.regs.get? .x12 = some s.output ∧
      if hi = 4 ∧ lo = 3 then
        t.regs.get? .PC = some (address l.actualEntry 72) ∧ t.regs.get? .x17 = some 1
      else if n = 0 then
        t.regs.get? .PC = some (address l.actualEntry 68) ∧ t.regs.get? .x17 = some 0
      else ScanStart l s t (k+2) n := by
  let a := before s (address s.span (k+2))
  let b := before s (address s.span (k+2+1))
  let hi := UInt8.ofBitVec a
  let lo := UInt8.ofBitVec b
  change ∃ t, Prefix s initial t (scanHead (key l s) k hi lo) ∧
      t.regs.get? .x12 = some s.output ∧
      if hi = 4 ∧ lo = 3 then
        t.regs.get? .PC = some (address l.actualEntry 72) ∧ t.regs.get? .x17 = some 1
      else if n = 0 then
        t.regs.get? .PC = some (address l.actualEntry 68) ∧ t.regs.get? .x17 = some 0
      else ScanStart l s t (k+2) n
  have hx10 := start.cursor
  have hx12 := start.out
  have hx13 := start.extent
  have hx17 := start.result
  have at42 := start.pc
  have p42 := Prefix.begin start.frame start.mem
  have add := stepAdd h .advance rfl p42.frame at42 (address s.span k) (by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      run_read _ .x10 _ (inStage initial _ _ _ (by decide) hx10)])
  let t44 := advance initial .x10 (address s.span (k+2)) (address l.actualEntry 44)
  have p44 : Prefix s initial t44 _ := p42.reg _ (by simp [ScratchRegister]) (by
    have htwo : sign_extend (m := 64) (2 : BitVec 12) = BitVec.ofNat 64 2 := by decide
    simpa only [htwo, addAddress] using add)
  let t48 := advance t44 .x14 (a.zeroExtend 64) (address l.actualEntry 48)
  have p48 : Prefix s initial t48 _ := p44.reg _ (by simp [ScratchRegister])
    (stepByte0 h (i := 44) (j := k+2) (Or.inr rfl) (by omega)
      p44.frame (by sigalgs_registers [t48, t44, hx10, hx12, hx13, hx17, at42]) p44.mem (by sigalgs_registers [t48, t44, hx10, hx12, hx13, hx17, at42]))
  let t52 := advance t48 .x15 (b.zeroExtend 64) (address l.actualEntry 52)
  have p52 : Prefix s initial t52 _ := p48.reg _ (by simp [ScratchRegister])
    (stepByte1 h (i := 48) (j := k+2) (Or.inr rfl) fit
      p48.frame (by sigalgs_registers [t52, t48, t44, hx10, hx12, hx13, hx17, at42]) p48.mem (by sigalgs_registers [t52, t48, t44, hx10, hx12, hx13, hx17, at42]))
  have h54 := stepAdd h .high rfl p52.frame (by sigalgs_registers [t52, t48, t44, hx10, hx12, hx13, hx17, at42])
    (0) (rfl)
  let t54 := advance t52 .x16 (4) (address l.actualEntry 54)
  have p54 : Prefix s initial t54 _ :=
    p52.reg _ (by simp [ScratchRegister]) (by exact h54)

  have high : a.zeroExtend 64 = (4 : Address) ↔ hi = 4 := byteEq a 4 (by decide)
  have low : b.zeroExtend 64 = (3 : Address) ↔ lo = 3 := byteEq b 3 (by decide)
  have resume (t64 : RAMMachine) (prefixEvents : List Access)
      (p64 : Prefix s initial t64 prefixEvents)
      (at64 : t64.regs.get? .PC = some (address l.actualEntry 64))
      (h10 : t64.regs.get? .x10 = some (address s.span (k+2)))
      (h12 : t64.regs.get? .x12 = some s.output)
      (h13 : t64.regs.get? .x13 = some (BitVec.ofNat 64 (n+2)))
      (h17 : t64.regs.get? .x17 = some 0) :
      ∃ t, Prefix s initial t (prefixEvents ++ events (key l s) [64, 66]) ∧
        t.regs.get? .x12 = some s.output ∧
        if n = 0 then t.regs.get? .PC = some (address l.actualEntry 68) ∧
          t.regs.get? .x17 = some 0 else ScanStart l s t (k+2) n := by
    have minus := stepAdd h .loop rfl p64.frame at64 (BitVec.ofNat 64 (n+2)) (by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x13 _ (inStage t64 _ _ _ (by decide) h13)])
    let t66 := advance t64 .x13 (BitVec.ofNat 64 n) (address l.actualEntry 66)
    have p66 : Prefix s initial t66 _ := p64.reg _ (by simp [ScratchRegister]) (by
      have hneg : sign_extend (m := 64) (-2 : BitVec 12) = (-2 : Address) := by decide
      simpa only [hneg, liftSub] using minus)
    have hn : (BitVec.ofNat 64 n ≠ 0) ↔ n ≠ 0 := by
      simp only [Ne, ← BitVec.toNat_inj, smallNat n (by omega), BitVec.toNat_zero]
      rfl
    by_cases hz : n = 0
    ·
      have edge66 := stepBranch h (i := 66) (wlen := 2) (target := 42)
        (rel := .BNE) (delta := (-24)) (a := 0) (b := 13)
        p66.frame (by decide) (by sigalgs_registers [t66, h10, h12, h13, h17, at64]) rfl (by decide) (by
          simp only [show sign_extend (m := 64) (-24 : BitVec 13) = (-24 : Address) by decide, address]
          bv_omega)
        (0) (BitVec.ofNat 64 n) (rfl) (by
          have rr : t66.regs.get? .x13 = some (BitVec.ofNat 64 n) := by sigalgs_registers [t66, h10, h12, h13, h17, at64]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x13 _ (inStage t66 _ _ _ (by decide) rr)]) false (by rw [ne_eq]; exact decide_eq_false (fun hn' => hn.mp hn' hz))
      let t68 := setPCs t66 (address l.actualEntry 68)
      have p68 : Prefix s initial t68 _ :=
        p66.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge66)

      refine ⟨t68, by simpa [events, List.append_assoc] using p68, by sigalgs_registers [t68, t66, h10, h12, h13, h17, at64], ?_⟩
      simp only [if_pos hz]
      exact ⟨by sigalgs_registers [t68, t66, h10, h12, h13, h17, at64], by sigalgs_registers [t68, t66, h10, h12, h13, h17, at64]⟩
    ·
      have edge66 := stepBranch h (i := 66) (wlen := 2) (target := 42)
        (rel := .BNE) (delta := (-24)) (a := 0) (b := 13)
        p66.frame (by decide) (by sigalgs_registers [t66, h10, h12, h13, h17, at64]) rfl (by decide) (by
          simp only [show sign_extend (m := 64) (-24 : BitVec 13) = (-24 : Address) by decide, address]
          bv_omega)
        (0) (BitVec.ofNat 64 n) (rfl) (by
          have rr : t66.regs.get? .x13 = some (BitVec.ofNat 64 n) := by sigalgs_registers [t66, h10, h12, h13, h17, at64]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x13 _ (inStage t66 _ _ _ (by decide) rr)]) true (by rw [ne_eq]; exact decide_eq_true (hn.mpr hz))
      let t42 := setPCs t66 (address l.actualEntry 42)
      have p42 : Prefix s initial t42 _ :=
        p66.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge66)

      refine ⟨t42, by simpa [events, List.append_assoc] using p42, by sigalgs_registers [t42, t66, h10, h12, h13, h17, at64], ?_⟩
      simp only [if_neg hz]
      exact ⟨by sigalgs_registers [t42, t66, h10, h12, h13, h17, at64],
        by sigalgs_registers [t42, t66, h10, h12, h13, h17, at64],
        by sigalgs_registers [t42, t66, h10, h12, h13, h17, at64],
        by sigalgs_registers [t42, t66, h10, h12, h13, h17, at64],
        by sigalgs_registers [t42, t66, h10, h12, h13, h17, at64], p42.frame, p42.mem⟩
  by_cases ha : hi = 4
  ·
    have edge54 := stepBranch h (i := 54) (wlen := 4) (target := 64)
      (rel := .BNE) (delta := 10) (a := 16) (b := 14)
      p54.frame (by decide) (by sigalgs_registers [t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]) rfl (by decide) (by
        simp only [show sign_extend (m := 64) (10 : BitVec 13) = (10 : Address) by decide, address]
        bv_omega)
      (4) (a.zeroExtend 64) (by
        have rr : t54.regs.get? .x16 = some (4) := by sigalgs_registers [t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x16 _ (inStage t54 _ _ _ (by decide) rr)]) (by
        have rr : t54.regs.get? .x14 = some (a.zeroExtend 64) := by sigalgs_registers [t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x14 _ (inStage t54 _ _ _ (by decide) rr)]) false (by rw [ne_eq]; exact decide_eq_false (fun hc => hc (high.mpr ha)))
    let t58 := setPCs t54 (address l.actualEntry 58)
    have p58 : Prefix s initial t58 _ :=
      p54.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge54)
    have h60 := stepAdd h .low rfl p58.frame (by sigalgs_registers [t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42])
      (0) (rfl)
    let t60 := advance t58 .x16 (3) (address l.actualEntry 60)
    have p60 : Prefix s initial t60 _ :=
      p58.reg _ (by simp [ScratchRegister]) (by exact h60)
    by_cases hb : lo = 3
    ·
      have edge60 := stepBranch h (i := 60) (wlen := 4) (target := 70)
        (rel := .BEQ) (delta := 10) (a := 16) (b := 15)
        p60.frame (by decide) (by sigalgs_registers [t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]) rfl (by decide) (by
          simp only [show sign_extend (m := 64) (10 : BitVec 13) = (10 : Address) by decide, address]
          bv_omega)
        (3) (b.zeroExtend 64) (by
          have rr : t60.regs.get? .x16 = some (3) := by sigalgs_registers [t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x16 _ (inStage t60 _ _ _ (by decide) rr)]) (by
          have rr : t60.regs.get? .x15 = some (b.zeroExtend 64) := by sigalgs_registers [t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x15 _ (inStage t60 _ _ _ (by decide) rr)]) true (by rw [eq_eq]; exact decide_eq_true (low.mpr hb))
      let t70 := setPCs t60 (address l.actualEntry 70)
      have p70 : Prefix s initial t70 _ :=
        p60.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge60)
      have h72 := stepAdd h .found rfl p70.frame (by sigalgs_registers [t70, t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42])
        (0) (rfl)
      let t72 := advance t70 .x17 (1) (address l.actualEntry 72)
      have p72 : Prefix s initial t72 _ :=
        p70.reg _ (by simp [ScratchRegister]) (by exact h72)

      refine ⟨t72, by simpa [scanHead, events, ha, hb] using p72,
        by sigalgs_registers [t72, t70, t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42], ?_⟩
      simp only [ha, hb, and_self, if_true]
      exact ⟨by sigalgs_registers [t72, t70, t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42],
        by sigalgs_registers [t72, t70, t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]⟩
    ·
      have edge60 := stepBranch h (i := 60) (wlen := 4) (target := 70)
        (rel := .BEQ) (delta := 10) (a := 16) (b := 15)
        p60.frame (by decide) (by sigalgs_registers [t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]) rfl (by decide) (by
          simp only [show sign_extend (m := 64) (10 : BitVec 13) = (10 : Address) by decide, address]
          bv_omega)
        (3) (b.zeroExtend 64) (by
          have rr : t60.regs.get? .x16 = some (3) := by sigalgs_registers [t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x16 _ (inStage t60 _ _ _ (by decide) rr)]) (by
          have rr : t60.regs.get? .x15 = some (b.zeroExtend 64) := by sigalgs_registers [t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x15 _ (inStage t60 _ _ _ (by decide) rr)]) false (by rw [eq_eq]; exact decide_eq_false (fun hc => hb (low.mp hc)))
      let t64 := setPCs t60 (address l.actualEntry 64)
      have p64 : Prefix s initial t64 _ :=
        p60.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge60)

      obtain ⟨t, path, out, more⟩ := resume t64 _ p64 (by sigalgs_registers [t64, t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]) (by sigalgs_registers [t64, t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42])
        (by sigalgs_registers [t64, t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]) (by sigalgs_registers [t64, t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]) (by sigalgs_registers [t64, t60, t58, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42])
      exact ⟨t, by simpa [scanHead, events, ha, hb] using path, out, by simpa [ha, hb] using more⟩
  ·
    have edge54 := stepBranch h (i := 54) (wlen := 4) (target := 64)
      (rel := .BNE) (delta := 10) (a := 16) (b := 14)
      p54.frame (by decide) (by sigalgs_registers [t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]) rfl (by decide) (by
        simp only [show sign_extend (m := 64) (10 : BitVec 13) = (10 : Address) by decide, address]
        bv_omega)
      (4) (a.zeroExtend 64) (by
        have rr : t54.regs.get? .x16 = some (4) := by sigalgs_registers [t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x16 _ (inStage t54 _ _ _ (by decide) rr)]) (by
        have rr : t54.regs.get? .x14 = some (a.zeroExtend 64) := by sigalgs_registers [t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x14 _ (inStage t54 _ _ _ (by decide) rr)]) true (by rw [ne_eq]; exact decide_eq_true (fun hc => ha (high.mp hc)))
    let t64 := setPCs t54 (address l.actualEntry 64)
    have p64 : Prefix s initial t64 _ :=
      p54.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge54)

    obtain ⟨t, path, out, more⟩ := resume t64 _ p64 (by sigalgs_registers [t64, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]) (by sigalgs_registers [t64, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42])
      (by sigalgs_registers [t64, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]) (by sigalgs_registers [t64, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42]) (by sigalgs_registers [t64, t54, t52, t48, t44, hx10, hx12, hx13, hx17, at42])
    exact ⟨t, by simpa [scanHead, events, ha] using path, out, by simpa [ha] using more⟩

theorem scan {l s} (h : Loaded l s) (initial : RAMMachine) (k n : Nat)
    (start : ScanStart l s initial k n)
    (positive : 2 ≤ n) (even : n % 2 = 0) (bound : n ≤ 65533)
    (fit : k+2+n ≤ s.count) :
    let bytes := slice (before s) (address s.span (k+2)) n
    ∃ last, Finished l s initial last (scanTrace (key l s) (k+2) bytes)
      (if containsP256 bytes then 1 else 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  let hi := UInt8.ofBitVec (before s (address s.span (k+2)))
  let lo := UInt8.ofBitVec (before s (address s.span (k+2+1)))
  let rest := slice (before s) (address s.span (k+2+2)) m
  have splitBytes : slice (before s) (address s.span (k+2)) (m+2) = hi :: lo :: rest := by
    rw [sliceFirst]
    simp [hi, lo, rest, addAddress]
  simp only [splitBytes, scanTrace, containsP256]
  obtain ⟨v, prefixRun, out, route⟩ := scanPair h initial k m start (by omega) bound
  change Prefix s initial v (scanHead (key l s) k hi lo) at prefixRun
  change (if hi = 4 ∧ lo = 3 then _ else _) at route
  have both : (hi == 4 && lo == 3) = true ↔ hi = 4 ∧ lo = 3 := by
    simp [Bool.and_eq_true]
  by_cases hit : hi = 4 ∧ lo = 3
  · rw [if_pos hit] at route
    obtain ⟨last, tail⟩ := finish h v prefixRun.frame prefixRun.mem route.1 out 1 route.2
    have ok := both.mpr hit
    refine ⟨last, ?_⟩
    simpa [scanHead, ok, hit, hit.1, List.append_assoc] using tail.prepend prefixRun
  · rw [if_neg hit] at route
    have ok : (hi == 4 && lo == 3) = false := by
      simpa [Bool.eq_false_iff] using fun h => hit (both.mp h)
    by_cases done : m = 0
    · rw [if_pos done] at route
      let t72 := setPCs v (address l.actualEntry 72)
      have p72 := prefixRun.pc (stepJump h prefixRun.frame route.1)
      have still (r : Register) (h₁ : Register.PC ≠ r) (h₂ : Register.nextPC ≠ r) :
          t72.regs.get? r = v.regs.get? r := by
        exact (read_put_other _ .PC r _ (Ne.symm h₁)).trans (read_put_other _ .nextPC r _ (Ne.symm h₂))
      obtain ⟨last, tail⟩ := finish h t72 p72.frame p72.mem (atSetPCs _ _)
        ((still .x12 (by decide) (by decide)).trans out) 0
        ((still .x17 (by decide) (by decide)).trans route.2)
      refine ⟨last, ?_⟩
      simpa [scanHead, ok, hit, rest, done, slice, List.append_assoc, beq_iff_eq] using tail.prepend p72
    · rw [if_neg done] at route
      obtain ⟨last, tail⟩ := scan h v (k+2) m route (by omega) (by omega) (by omega) (by omega)
      have notEmpty : rest.isEmpty = false := by
        cases hs : rest with
        | nil =>
          have hl := congrArg List.length hs
          simp [rest, sliceLength] at hl
          contradiction
        | cons a tail => rfl
      refine ⟨last, ?_⟩
      simpa [scanHead, ok, hit, notEmpty, rest, List.append_assoc, beq_iff_eq] using tail.prepend prefixRun
termination_by n

theorem wireOnGuardsFalse (p : Public) (lengthEq : p.bytes.length = p.extent)
    (h : ¬ guards p = true) : wireOffers p.bytes = false := by
  cases hs : p.bytes with
  | nil => rfl
  | cons hi tail =>
    cases tail with
    | nil => rfl
    | cons lo rest =>
      have hlen : p.extent = rest.length + 2 := by simp [hs] at lengthEq; omega
      have tests : (2 ≤ rest.length ∧ rest.length + 2 ≤ 65535 ∧ rest.length % 2 = 0) ↔
          (4 ≤ p.extent ∧ p.extent ≤ 65535 ∧ p.extent % 2 = 0) := by omega
      have hfail : ¬ (rest.length + 2 ≤ 65535 ∧ 2 ≤ rest.length ∧
          rest.length % 2 = 0 ∧ uint16 hi lo = rest.length) := by
        intro ⟨ma, mi, par, _⟩
        have ok := tests.mp ⟨mi, ma, par⟩
        simp [guards, ok] at h
      simp only [wireOffers, decide_eq_false hfail, Bool.false_and]

theorem checkedPath {l s} (h : Loaded l s) :
    let p := key l s
    ∃ t, Finished l s s.machine t (trace p) (reference p.bytes).2 := by
  let p := key l s
  change ∃ t, Finished l s s.machine t (trace p) (reference p.bytes).2
  have len : p.bytes.length = p.extent := sliceLength _ _ _
  have ext : p.extent = s.count := rfl
  obtain ⟨v, head, vp, vspan, vout, vlen, vzero⟩ := checkEntry l s h
  change Prefix s s.machine v (entryTrace p) at head
  change v.regs.get? .PC = some (address l.actualEntry (if guards p then 24 else 72)) at vp
  simp only [reference, reference_correct p.bytes]
  by_cases good : guards p = true
  · obtain ⟨lower, upper, parity⟩ : 4 ≤ s.count ∧ s.count ≤ 65535 ∧ s.count % 2 = 0 := by
      simpa only [guards, decide_eq_true_eq, ext] using good
    let hi := UInt8.ofBitVec (before s (address s.span 0))
    let lo := UInt8.ofBitVec (before s (address s.span 1))
    let rest := slice (before s) (address s.span 2) (s.count-2)
    have bytes : p.bytes = hi :: lo :: rest := by
      have hge : s.count - 2 + 2 = s.count := by omega
      change slice (before s) s.span s.count = _
      rw [← hge, sliceFirst]
      simp [hi, lo, rest, address, hge]
    obtain ⟨u, middle, uout, uzero, route⟩ := checkValidation l s h v head.frame head.mem
      (by simpa only [good, if_true] using vp) vspan vout vlen vzero lower
    change (if uint16 hi lo = s.count - 2 then ScanStart l s u 0 (s.count-2)
      else u.regs.get? .PC = some (address l.actualEntry 72)) at route
    by_cases same : uint16 hi lo = s.count - 2
    · rw [if_pos same] at route
      obtain ⟨last, tail⟩ := scan h u 0 (s.count-2) route (by omega) (by omega) (by omega) (by omega)
      have bound : s.count - 2 + 2 ≤ 65535 := by omega
      have min : 2 ≤ s.count - 2 := by omega
      have even : (s.count-2) % 2 = 0 := by omega
      have bound' : s.count - 2 ≤ 65533 := by omega
      refine ⟨last, ?_⟩
      simpa [traceSplit, good, bytes, rest, sliceLength, same, wireOffers, bound, min, even, bound'] using
        (tail.prepend middle).prepend head
    · rw [if_neg same] at route
      obtain ⟨last, tail⟩ := finish h u middle.frame middle.mem route uout 0 uzero
      refine ⟨last, ?_⟩
      simpa [traceSplit, good, bytes, rest, sliceLength, same, wireOffers] using (tail.prepend middle).prepend head
  · rw [if_neg good] at vp
    obtain ⟨last, tail⟩ := finish h v head.frame head.mem vp vout 0 vzero
    refine ⟨last, ?_⟩
    simpa [traceSplit, good, wireOnGuardsFalse p len good] using tail.prepend head

end Quic.SigalgsOk.RISCV64
