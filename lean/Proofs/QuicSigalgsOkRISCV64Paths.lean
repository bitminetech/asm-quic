import Proofs.RISCV64RegisterPresence
import Proofs.QuicSigalgsOkRISCV64Steps
import Proofs.QuicSigalgsOkReference
import Proofs.QuicSigalgsOkBaseline

noncomputable section
namespace Quic.SigalgsOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

/-- Normalize the register projection through the named pre-write states. -/
syntax "sigalgs_registers " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| sigalgs_registers [$rules,*]) =>
    `(tactic| first | assumption |
      simp [advance, setPCs, put, Std.ExtDHashMap.get?_insert, $rules,*])

/-- A path prefix before the sole output write. Its grants are anchored to
the original guest and its reads retain the original live RAM contents. -/
structure Prefix (s : Guest) (first last : RAMMachine) (trace : List Access) : Prop where
  run : Executes trace first last
  frame : ProtectedFrame s.footprint s.machine last
  mem : last.mem = s.machine.mem
  kept : RetainsRegs first last

theorem Prefix.begin {s : Guest} {t : RAMMachine}
    (fr : ProtectedFrame s.footprint s.machine t) (mem : t.mem = s.machine.mem) :
    Prefix s t t [] := ⟨.stop _, fr, mem, .refl t⟩

theorem Prefix.reg {s : Guest} {a t : RAMMachine} {events : List Access}
    (p : Prefix s a t events) {r : Register} (value : RegisterType r) {pc : Address}
    (scratch : ScratchRegister r) {e : Access}
    (step : Executes [e] t (advance t r value pc)) :
    Prefix s a (advance t r value pc) (events ++ [e]) :=
  ⟨p.run.append step, frame_trans p.frame (frameAdvance _ _ r value pc scratch), p.mem,
    ((p.kept.set .nextPC pc).set r value).set .PC pc⟩

theorem Prefix.pc {s : Guest} {a t : RAMMachine} {events : List Access}
    (p : Prefix s a t events) {pc : Address} {e : Access}
    (step : Executes [e] t (setPCs t pc)) :
    Prefix s a (setPCs t pc) (events ++ [e]) :=
  ⟨p.run.append step, frame_trans p.frame (frameSetPCs _ _ pc), p.mem,
    (p.kept.set .nextPC pc).set .PC pc⟩

theorem bitLength (w : Address) : (BitVec.ofNat 64 w.toNat) = w :=
  BitVec.ofNat_toNat 64 w

theorem liftSub (n : Nat) : BitVec.ofNat 64 (n+2) + (-2 : Address) = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add]
  bv_omega

theorem smallNat (n : Nat) (h : n < 2^64) : (BitVec.ofNat 64 n).toNat = n :=
  by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem parityWord (n : Address) : n &&& 1 = BitVec.ofNat 64 (n.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and]
  omega

theorem addAddress (a : Address) (i j : Nat) :
    address a i + BitVec.ofNat 64 j = address a (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem sliceLength (r : Address → BitVec 8) (p : Address) (n : Nat) :
    (slice r p n).length = n := by
  induction n generalizing p <;> simp [slice, *]

theorem sliceFirst (r : Address → BitVec 8) (p : Address) (n : Nat) :
    slice r p (n+2) =
      UInt8.ofBitVec (r p) :: UInt8.ofBitVec (r (p+1)) :: slice r (p+2) n := by
  simp only [slice]
  have hbyte (i : BitVec 8) : UInt8.ofNat i.toNat = UInt8.ofBitVec i := by
    apply UInt8.toBitVec_inj.mp
    change BitVec.ofNat 8 i.toNat = i
    exact BitVec.ofNat_toNat 8 i
  simp only [hbyte, BitVec.add_assoc]
  rfl

theorem packedTag (a b : BitVec 8) :
    (((a.zeroExtend 64) <<< 8) ||| b.zeroExtend 64).toNat =
      uint16 (UInt8.ofBitVec a) (UInt8.ofBitVec b) := by
  have ha := a.isLt
  have hb := b.isLt
  have maxValue : a.toNat <<< 8 < 2^64 := by simp [Nat.shiftLeft_eq]; omega
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth]
  have ha' : a.toNat % 2^64 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have hb' : b.toNat % 2^64 = b.toNat := Nat.mod_eq_of_lt (by omega)
  rw [ha', hb', Nat.mod_eq_of_lt maxValue, ← Nat.shiftLeft_add_eq_or_of_lt hb]
  simp [uint16, UInt8.toNat, Nat.shiftLeft_eq]

def guards (p : Public) : Bool :=
  decide (4 ≤ p.extent ∧ p.extent ≤ 65535 ∧ p.extent % 2 = 0)

def entryTrace (p : Public) : List Access :=
  event p 0 (some (p.countPointer, 8)) :: events p [2, 4, 6] ++
    if p.extent < 4 then [] else
      events p [10, 12, 14] ++ if 65535 < p.extent then [] else events p [18, 22]

def validationTrace (p : Public) : List Access :=
  [readAt p 24 0, readAt p 28 1, event p 32, event p 34, event p 36, event p 38]

theorem traceSplit (p : Public) :
    trace p = entryTrace p ++
      if guards p then validationTrace p ++
        (match p.bytes with
          | hi :: lo :: rest => if uint16 hi lo = rest.length then scanTrace p 2 rest else store p
          | _ => store p)
      else store p := by
  have h1 : 4 ≤ p.extent ↔ ¬p.extent < 4 := by omega
  have h2 : p.extent ≤ 65535 ↔ ¬65535 < p.extent := by omega
  by_cases hs : p.extent < 4 <;> by_cases hl : 65535 < p.extent <;> by_cases hpar : p.extent % 2 = 0
  all_goals
    simp [trace, entryTrace, validationTrace, guards, events, h1, h2, hs, hl, hpar]
  cases p.bytes with
  | nil => rfl
  | cons hi tail => cases tail <;> rfl


private theorem below_eq (a b : Address) :
    condition .BLTU a b = decide (a.toNat < b.toNat) := by
  simp [condition, zopz0zI_u, Sail.BitVec.toNatInt]

theorem ne_eq (a b : Address) :
    condition .BNE a b = decide (a ≠ b) := by
  by_cases same : a = b <;> simp [condition, same]

theorem eq_eq (a b : Address) :
    condition .BEQ a b = decide (a = b) := by
  by_cases same : a = b <;> simp [condition, same]

/-- Execute the three structural guards before any byte load. -/
theorem checkEntry (l : Load .linuxRV) (s : Guest) (h : Loaded l s) :
    let p := key l s
    ∃ t, Prefix s s.machine t (entryTrace p) ∧
      t.regs.get? .PC = some (address l.actualEntry (if guards p then 24 else 72)) ∧
      t.regs.get? .x10 = some s.span ∧ t.regs.get? .x12 = some s.output ∧
      t.regs.get? .x13 = some (word s s.countPointer) ∧ t.regs.get? .x17 = some 0 := by
  let p := key l s
  let w := word s s.countPointer
  let initial := s.machine
  have p0 : Prefix s initial initial [] := Prefix.begin (frame_refl _ _) rfl
  have at0 : initial.regs.get? .PC = some (address l.actualEntry 0) := by
    simpa [initial, address] using h.atPC
  have hx10 : initial.regs.get? .x10 = some s.span := h.atSpan
  have hx12 : initial.regs.get? .x12 = some s.output := h.atOutput
  have hx11 : initial.regs.get? .x11 = some s.countPointer := h.atCount
  let t2 := advance initial .x13 w (address l.actualEntry 2)
  have p2 : Prefix s initial t2 _ := p0.reg _ (by simp [ScratchRegister])
    (stepLengthLoad h p0.frame at0 rfl hx11)
  have wExtent : p.extent = w.toNat := rfl
  have h1 : 4 ≤ w.toNat ↔ ¬w.toNat < 4 := by omega
  have h2 : w.toNat ≤ 65535 ↔ ¬65535 < w.toNat := by omega
  change ∃ t, Prefix s initial t (entryTrace p) ∧
      t.regs.get? .PC = some (address l.actualEntry (if guards p then 24 else 72)) ∧
      t.regs.get? .x10 = some s.span ∧ t.regs.get? .x12 = some s.output ∧
      t.regs.get? .x13 = some w ∧ t.regs.get? .x17 = some 0
  have h4 := stepAdd h .clearFound rfl p2.frame (by sigalgs_registers [t2, hx10, hx11, hx12, at0])
    (0) (rfl)
  let t4 := advance t2 .x17 (0) (address l.actualEntry 4)
  have p4 : Prefix s initial t4 _ :=
    p2.reg _ (by simp [ScratchRegister]) (by exact h4)
  have h6 := stepAdd h .minimum rfl p4.frame (by sigalgs_registers [t4, t2, hx10, hx11, hx12, at0])
    (0) (rfl)
  let t6 := advance t4 .x14 (4) (address l.actualEntry 6)
  have p6 : Prefix s initial t6 _ :=
    p4.reg _ (by simp [ScratchRegister]) (by exact h6)
  by_cases hs : w.toNat < 4
  ·
    have edge6 := stepBranch h (i := 6) (wlen := 4) (target := 72)
      (rel := .BLTU) (delta := 66) (a := 14) (b := 13)
      p6.frame (by decide) (by sigalgs_registers [t6, t4, t2, hx10, hx11, hx12, at0]) rfl (by decide) (by
        simp only [show sign_extend (m := 64) (66 : BitVec 13) = (66 : Address) by decide, address]
        bv_omega)
      (4) (w) (by
        have rr : t6.regs.get? .x14 = some (4) := by sigalgs_registers [t6, t4, t2, hx10, hx11, hx12, at0]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x14 _ (inStage t6 _ _ _ (by decide) rr)]) (by
        have rr : t6.regs.get? .x13 = some (w) := by sigalgs_registers [t6, t4, t2, hx10, hx11, hx12, at0]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x13 _ (inStage t6 _ _ _ (by decide) rr)]) true (by simp [below_eq, hs])
    let t72 := setPCs t6 (address l.actualEntry 72)
    have p72 : Prefix s initial t72 _ :=
      p6.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge6)
    refine ⟨t72, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [entryTrace, events, wExtent, hs] using p72
    · simp only [guards, wExtent, h1, hs, not_true_eq_false, false_and, decide_false, Bool.false_eq_true, if_false]
      sigalgs_registers [t72, t6, t4, t2, hx10, hx11, hx12, at0]
    all_goals sigalgs_registers [t72, t6, t4, t2, hx10, hx11, hx12, at0]
  ·
    have edge6 := stepBranch h (i := 6) (wlen := 4) (target := 72)
      (rel := .BLTU) (delta := 66) (a := 14) (b := 13)
      p6.frame (by decide) (by sigalgs_registers [t6, t4, t2, hx10, hx11, hx12, at0]) rfl (by decide) (by
        simp only [show sign_extend (m := 64) (66 : BitVec 13) = (66 : Address) by decide, address]
        bv_omega)
      (4) (w) (by
        have rr : t6.regs.get? .x14 = some (4) := by sigalgs_registers [t6, t4, t2, hx10, hx11, hx12, at0]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x14 _ (inStage t6 _ _ _ (by decide) rr)]) (by
        have rr : t6.regs.get? .x13 = some (w) := by sigalgs_registers [t6, t4, t2, hx10, hx11, hx12, at0]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x13 _ (inStage t6 _ _ _ (by decide) rr)]) false (by simp [below_eq, hs])
    let t10 := setPCs t6 (address l.actualEntry 10)
    have p10 : Prefix s initial t10 _ :=
      p6.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge6)
    let t12 := advance t10 .x14 65536 (address l.actualEntry 12)
    have p12 : Prefix s initial t12 _ := p10.reg _ (by simp [ScratchRegister])
      (stepUpper h p10.frame (by sigalgs_registers [t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]))
    have h14 := stepAdd h .ceiling rfl p12.frame (by sigalgs_registers [t12, t10, t6, t4, t2, hx10, hx11, hx12, at0])
      (65536) (by
      have rr : t12.regs.get? .x14 = some (65536) := by sigalgs_registers [t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x14 _ (inStage t12 _ _ _ (by decide) rr)])
    let t14 := advance t12 .x14 (65535) (address l.actualEntry 14)
    have p14 : Prefix s initial t14 _ :=
      p12.reg _ (by simp [ScratchRegister]) (by exact h14)
    by_cases hl : 65535 < w.toNat
    ·
      have edge14 := stepBranch h (i := 14) (wlen := 4) (target := 72)
        (rel := .BLTU) (delta := 58) (a := 13) (b := 14)
        p14.frame (by decide) (by sigalgs_registers [t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]) rfl (by decide) (by
          simp only [show sign_extend (m := 64) (58 : BitVec 13) = (58 : Address) by decide, address]
          bv_omega)
        (w) (65535) (by
          have rr : t14.regs.get? .x13 = some (w) := by sigalgs_registers [t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x13 _ (inStage t14 _ _ _ (by decide) rr)]) (by
          have rr : t14.regs.get? .x14 = some (65535) := by sigalgs_registers [t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x14 _ (inStage t14 _ _ _ (by decide) rr)]) true (by simp [below_eq, hl])
      let t72 := setPCs t14 (address l.actualEntry 72)
      have p72 : Prefix s initial t72 _ :=
        p14.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge14)
      refine ⟨t72, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [entryTrace, events, wExtent, hs, hl] using p72
      · simp only [guards, wExtent, h2, hl, not_true_eq_false, false_and, and_false, decide_false, Bool.false_eq_true, if_false]
        sigalgs_registers [t72, t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]
      all_goals sigalgs_registers [t72, t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]
    ·
      have edge14 := stepBranch h (i := 14) (wlen := 4) (target := 72)
        (rel := .BLTU) (delta := 58) (a := 13) (b := 14)
        p14.frame (by decide) (by sigalgs_registers [t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]) rfl (by decide) (by
          simp only [show sign_extend (m := 64) (58 : BitVec 13) = (58 : Address) by decide, address]
          bv_omega)
        (w) (65535) (by
          have rr : t14.regs.get? .x13 = some (w) := by sigalgs_registers [t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x13 _ (inStage t14 _ _ _ (by decide) rr)]) (by
          have rr : t14.regs.get? .x14 = some (65535) := by sigalgs_registers [t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]
          simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
            run_read _ .x14 _ (inStage t14 _ _ _ (by decide) rr)]) false (by simp [below_eq, hl])
      let t18 := setPCs t14 (address l.actualEntry 18)
      have p18 : Prefix s initial t18 _ :=
        p14.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge14)
      let t22 := advance t18 .x14 (w &&& 1) (address l.actualEntry 22)
      have p22 : Prefix s initial t22 _ := p18.reg _ (by simp [ScratchRegister])
        (stepParity h w p18.frame (by sigalgs_registers [t22, t18, t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]) (by sigalgs_registers [t22, t18, t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]))
      have parity : (w &&& 1) ≠ 0 ↔ w.toNat % 2 ≠ 0 := by
        rw [parityWord]
        simp [← BitVec.toNat_inj, BitVec.toNat_ofNat]
        omega
      by_cases he : w.toNat % 2 = 0
      ·
        have edge22 := stepBranch h (i := 22) (wlen := 2) (target := 72)
          (rel := .BNE) (delta := 50) (a := 0) (b := 14)
          p22.frame (by decide) (by sigalgs_registers [t22, t18, t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]) rfl (by decide) (by
            simp only [show sign_extend (m := 64) (50 : BitVec 13) = (50 : Address) by decide, address]
            bv_omega)
          (0) (w &&& 1) (rfl) (by
            have rr : t22.regs.get? .x14 = some (w &&& 1) := by sigalgs_registers [t22, t18, t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]
            simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
              run_read _ .x14 _ (inStage t22 _ _ _ (by decide) rr)]) false (by rw [ne_eq]; exact decide_eq_false (fun hn => parity.mp hn he))
        let t24 := setPCs t22 (address l.actualEntry 24)
        have p24 : Prefix s initial t24 _ :=
          p22.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge22)
        refine ⟨t24, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [entryTrace, events, wExtent, hs, hl, he] using p24
        · simp only [guards, wExtent, h1, h2, hs, hl, he, not_false_eq_true, true_and, and_true, decide_true, decide_false, Bool.false_eq_true, if_true, if_false]
          sigalgs_registers [t24, t22, t18, t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]
        all_goals sigalgs_registers [t24, t22, t18, t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]
      ·
        have edge22 := stepBranch h (i := 22) (wlen := 2) (target := 72)
          (rel := .BNE) (delta := 50) (a := 0) (b := 14)
          p22.frame (by decide) (by sigalgs_registers [t22, t18, t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]) rfl (by decide) (by
            simp only [show sign_extend (m := 64) (50 : BitVec 13) = (50 : Address) by decide, address]
            bv_omega)
          (0) (w &&& 1) (rfl) (by
            have rr : t22.regs.get? .x14 = some (w &&& 1) := by sigalgs_registers [t22, t18, t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]
            simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
              run_read _ .x14 _ (inStage t22 _ _ _ (by decide) rr)]) true (by rw [ne_eq]; exact decide_eq_true (parity.mpr he))
        let t72 := setPCs t22 (address l.actualEntry 72)
        have p72 : Prefix s initial t72 _ :=
          p22.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge22)
        refine ⟨t72, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [entryTrace, events, wExtent, hs, hl, he] using p72
        · simp only [guards, wExtent, h1, h2, hs, hl, he, not_false_eq_true, true_and, and_true, decide_true, decide_false, Bool.false_eq_true, if_true, if_false]
          sigalgs_registers [t72, t22, t18, t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]
        all_goals sigalgs_registers [t72, t22, t18, t14, t12, t10, t6, t4, t2, hx10, hx11, hx12, at0]

structure ScanStart (l : Load .linuxRV) (s : Guest) (t : RAMMachine) (k n : Nat) : Prop where
  pc : t.regs.get? .PC = some (address l.actualEntry 42)
  cursor : t.regs.get? .x10 = some (address s.span k)
  extent : t.regs.get? .x13 = some (BitVec.ofNat 64 n)
  out : t.regs.get? .x12 = some s.output
  result : t.regs.get? .x17 = some 0
  frame : ProtectedFrame s.footprint s.machine t
  mem : t.mem = s.machine.mem

theorem checkValidation (l : Load .linuxRV) (s : Guest) (h : Loaded l s) (initial : RAMMachine)
    (fr : ProtectedFrame s.footprint s.machine initial) (mem : initial.mem = s.machine.mem)
    (at24 : initial.regs.get? .PC = some (address l.actualEntry 24))
    (hx10 : initial.regs.get? .x10 = some s.span) (hx12 : initial.regs.get? .x12 = some s.output)
    (hx13 : initial.regs.get? .x13 = some (word s s.countPointer))
    (hx17 : initial.regs.get? .x17 = some 0) (lower : 4 ≤ s.count) :
    let a := before s (address s.span 0)
    let b := before s (address s.span 1)
    ∃ t, Prefix s initial t (validationTrace (key l s)) ∧
      t.regs.get? .x12 = some s.output ∧ t.regs.get? .x17 = some 0 ∧
      if uint16 (UInt8.ofBitVec a) (UInt8.ofBitVec b) = s.count - 2 then
        ScanStart l s t 0 (s.count-2)
      else t.regs.get? .PC = some (address l.actualEntry 72) := by
  let a := before s (address s.span 0)
  let b := before s (address s.span 1)
  let w := word s s.countPointer
  let n := s.count-2
  let tag := (a.zeroExtend 64 <<< 8) ||| b.zeroExtend 64
  have htag : tag.toNat = uint16 (UInt8.ofBitVec a) (UInt8.ofBitVec b) := packedTag a b
  have rem : w + (-2 : Address) = BitVec.ofNat 64 n := by
    have len : w.toNat = n+2 := by change s.count = s.count-2+2; omega
    calc
      w + (-2 : Address) = BitVec.ofNat 64 w.toNat + (-2 : Address) :=
        congrArg (fun q : Address => q + (-2 : Address)) (bitLength w).symm
      _ = BitVec.ofNat 64 n := by rw [len, liftSub]
  have nNat : (BitVec.ofNat 64 n).toNat = n := by
    apply smallNat
    have hlt := w.isLt
    change s.count < 2^64 at hlt
    dsimp [n]; omega
  let p24 : Prefix s initial initial [] := Prefix.begin fr mem
  have hx10' : initial.regs.get? .x10 = some (address s.span 0) := by simpa [address] using hx10
  let t28 := advance initial .x14 (a.zeroExtend 64) (address l.actualEntry 28)
  have p28 : Prefix s initial t28 _ := p24.reg _ (by simp [ScratchRegister])
    (stepByte0 h (i := 24) (j := 0) (Or.inl rfl) (by omega) fr at24 mem hx10')
  let t32 := advance t28 .x15 (b.zeroExtend 64) (address l.actualEntry 32)
  have p32 : Prefix s initial t32 _ := p28.reg _ (by simp [ScratchRegister])
    (stepByte1 h (i := 28) (j := 0) (Or.inl rfl) (by omega) p28.frame
      (by simp [t28, atAdvance]) p28.mem (by sigalgs_registers [t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]))
  let t34 := advance t32 .x14 (a.zeroExtend 64 <<< 8) (address l.actualEntry 34)
  have p34 : Prefix s initial t34 _ := p32.reg _ (by simp [ScratchRegister])
    (stepShift h _ p32.frame (by sigalgs_registers [t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]) (by sigalgs_registers [t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]))
  let t36 := advance t34 .x14 tag (address l.actualEntry 36)
  have p36 : Prefix s initial t36 _ := p34.reg _ (by simp [ScratchRegister])
    (stepOr h _ _ p34.frame (by sigalgs_registers [t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]) (by sigalgs_registers [t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]) (by sigalgs_registers [t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]))
  have h38 := stepAdd h .payload rfl p36.frame (by sigalgs_registers [t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]) w
    (by
      have rr : t36.regs.get? .x13 = some w := by sigalgs_registers [t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x13 _ (inStage t36 _ _ _ (by decide) rr)])
  let t38 := advance t36 .x13 (BitVec.ofNat 64 n) (address l.actualEntry 38)
  have p38 : Prefix s initial t38 _ := p36.reg _ (by simp [ScratchRegister]) (by
    have eq : sign_extend (m := 64) (-2 : BitVec 12) = (-2 : Address) := by decide
    simpa only [eq, rem] using h38)
  have exactLength : (BitVec.ofNat 64 n = tag) ↔ uint16 (UInt8.ofBitVec a) (UInt8.ofBitVec b) = n := by
    rw [← BitVec.toNat_inj, htag, nNat, eq_comm]
  by_cases ok : uint16 (UInt8.ofBitVec a) (UInt8.ofBitVec b) = n
  ·
    have edge38 := stepBranch h (i := 38) (wlen := 4) (target := 72)
      (rel := .BNE) (delta := 34) (a := 14) (b := 13)
      p38.frame (by decide) (by sigalgs_registers [t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]) rfl (by decide) (by
        simp only [show sign_extend (m := 64) (34 : BitVec 13) = (34 : Address) by decide, address]
        bv_omega)
      (tag) (BitVec.ofNat 64 n) (by
        have rr : t38.regs.get? .x14 = some (tag) := by sigalgs_registers [t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x14 _ (inStage t38 _ _ _ (by decide) rr)]) (by
        have rr : t38.regs.get? .x13 = some (BitVec.ofNat 64 n) := by sigalgs_registers [t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x13 _ (inStage t38 _ _ _ (by decide) rr)]) false (by rw [ne_eq]; exact decide_eq_false (fun hn => hn (exactLength.mpr ok)))
    let t42 := setPCs t38 (address l.actualEntry 42)
    have p42 : Prefix s initial t42 _ :=
      p38.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge38)
    refine ⟨t42, p42, ?_, ?_, ?_⟩
    · sigalgs_registers [t42, t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]
    · sigalgs_registers [t42, t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]
    · rw [if_pos ok]
      exact ⟨by sigalgs_registers [t42, t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n],
        by sigalgs_registers [t42, t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n],
        by sigalgs_registers [t42, t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n],
        by sigalgs_registers [t42, t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n],
        by sigalgs_registers [t42, t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n], p42.frame, p42.mem⟩
  ·
    have edge38 := stepBranch h (i := 38) (wlen := 4) (target := 72)
      (rel := .BNE) (delta := 34) (a := 14) (b := 13)
      p38.frame (by decide) (by sigalgs_registers [t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]) rfl (by decide) (by
        simp only [show sign_extend (m := 64) (34 : BitVec 13) = (34 : Address) by decide, address]
        bv_omega)
      (tag) (BitVec.ofNat 64 n) (by
        have rr : t38.regs.get? .x14 = some (tag) := by sigalgs_registers [t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x14 _ (inStage t38 _ _ _ (by decide) rr)]) (by
        have rr : t38.regs.get? .x13 = some (BitVec.ofNat 64 n) := by sigalgs_registers [t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
          run_read _ .x13 _ (inStage t38 _ _ _ (by decide) rr)]) true (by rw [ne_eq]; exact decide_eq_true (fun he => ok (exactLength.mp he)))
    let t72 := setPCs t38 (address l.actualEntry 72)
    have p72 : Prefix s initial t72 _ :=
      p38.pc (by simpa only [Bool.false_eq_true, if_false, if_true] using edge38)
    refine ⟨t72, p72, ?_, ?_, ?_⟩
    · sigalgs_registers [t72, t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]
    · sigalgs_registers [t72, t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]
    · rw [if_neg ok]
      sigalgs_registers [t72, t38, t36, t34, t32, t28, hx10, hx10', hx12, hx13, hx17, at24, w, tag, address, n]

end Quic.SigalgsOk.RISCV64
