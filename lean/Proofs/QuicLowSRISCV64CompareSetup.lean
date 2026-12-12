import Proofs.QuicLowSRISCV64Run

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

noncomputable section
namespace Quic.LowS.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def Comparison.setup : Comparison → Nat
  | .half => 32
  | .order => 84

def setupEvents (p : Public) (c : Comparison) : List Access :=
  [event p.entry c.setup, event p.entry (c.setup + 4), event p.entry (c.setup + 8)] ++
    match c with | .half => [event p.entry 44] | .order => []

theorem comparisonSetup {l s t c} (h : Loaded l s)
    (f : ProtectedFrame fullRAM s.machine t)
    (pc : t.regs.get? .PC = some (address l.actualEntry c.setup))
    (buf : t.regs.get? .x10 = some s.buffer)
    (size : c = .order → t.regs.get? .x5 = some 32) :
    ∃ u, Executes (setupEvents (key l s) c) t u ∧ AtCompare l s u c 0 := by
  let base := l.actualEntry
  let a := address base c.setup + sign_extend (m := 64) (2#20 ++ 0#12)
  let table := address base (halfOffset + c.strength)
  let pc1 := address base (c.setup + 4)
  let pc2 := address base (c.setup + 8)
  let pc3 := address base (c.setup + 12)
  let t1 := advance t .x11 a pc1
  let t2 := advance t1 .x11 table pc2
  let t3 := advance t2 .x12 0 pc3
  have f1 : ProtectedFrame fullRAM s.machine t1 := writeFrame f .x11 a pc1
  have f2 : ProtectedFrame fullRAM s.machine t2 := writeFrame f1 .x11 table pc2
  have f3 : ProtectedFrame fullRAM s.machine t3 := writeFrame f2 .x12 0 pc3
  have r1 : Executes [event base c.setup] t t1 :=
    stepUpper h .x11 ⟨f.1, fun p _ => f.2 p trivial⟩
      (by cases c <;> decide) pc (by cases c <;> rfl)
  have r2 : Executes [event base (c.setup + 4)] t1 t2 := by
    have branch : ∃ off : BitVec 12, expandedAt (c.setup + 4) =
        some (4, .ITYPE (off, r 11, r 11, .ADDI)) ∧
        a + sign_extend (m := 64) off = table := by
      cases c with
      | half =>
        refine ⟨-982, rfl, ?_⟩
        change ((base + 32#64) + 8192#64) + (-982#64) = base + 7242#64
        simp only [BitVec.add_assoc]
        rw [show 32#64 + (8192#64 + (-982#64)) = 7242#64 by decide]
      | order =>
        refine ⟨-1002, rfl, ?_⟩
        change ((base + 84#64) + 8192#64) + (-1002#64) = base + 7274#64
        simp only [BitVec.add_assoc]
        rw [show 84#64 + (8192#64 + (-1002#64)) = 7274#64 by decide]
    obtain ⟨off, ins, addr⟩ := branch
    have run := stepAdd h UsedReg.x11 ⟨f1.1, fun p _ => f1.2 p trivial⟩
      (by cases c <;> decide) (atAdvance _ _ _ _) ins a
      (stagedReg .x11 _ (regAdvanceSame (r := .x11) t a pc1 (by decide)))
    rw [addr] at run
    simpa only [t2, pc2, Nat.add_assoc] using run
  have r3 : Executes [event base (c.setup + 8)] t2 t3 := by
    cases c <;> exact stepAdd h UsedReg.x12 ⟨f2.1, fun p _ => f2.2 p trivial⟩
      (by decide) (atAdvance _ _ _ _) rfl 0 (readZero _)
  have keep {q : Register} {v : RegisterType q} (n : q ≠ .nextPC) (p : q ≠ .PC)
      (x11 : q ≠ .x11) (x12 : q ≠ .x12) (read : t.regs.get? q = some v) :
      t3.regs.get? q = some v :=
    (regAdvanceOther (r := .x12) t2 0 pc3 n p x12).trans
      ((regAdvanceOther (r := .x11) t1 table pc2 n p x11).trans
        ((regAdvanceOther (r := .x11) t a pc1 n p x11).trans read))
  have b3 := keep (by decide) (by decide) (by decide) (by decide) buf
  have q3 : t3.regs.get? .x11 = some table :=
    (regAdvanceOther (r := .x12) (q := .x11) t2 0 pc3 (by decide) (by decide) (by decide)).trans
      (regAdvanceSame (r := .x11) t1 table pc2 (by decide))
  have i3 : t3.regs.get? .x12 = some 0 :=
    regAdvanceSame (r := .x12) t2 0 pc3 (by decide)
  cases c with
  | order =>
    exact ⟨t3, r1.append (r2.append r3), atAdvance _ _ _ _, b3, q3, i3,
      keep (by decide) (by decide) (by decide) (by decide) (size rfl), f3⟩
  | half =>
    let p4 := address base 48
    let t4 := advance t3 .x5 32 p4
    have r4 : Executes [event base 44] t3 t4 :=
      stepAdd h UsedReg.x5 ⟨f3.1, fun p _ => f3.2 p trivial⟩
        (by decide) (atAdvance _ _ _ _) rfl 0 (readZero _)
    have restore {q : Register} {v : RegisterType q} (n : q ≠ .nextPC) (p : q ≠ .PC)
        (x5 : q ≠ .x5) (read : t3.regs.get? q = some v) : t4.regs.get? q = some v :=
      (regAdvanceOther (r := .x5) t3 32 p4 n p x5).trans read
    exact ⟨t4, r1.append (r2.append (r3.append r4)), atAdvance _ _ _ _,
      restore (by decide) (by decide) (by decide) b3,
      restore (by decide) (by decide) (by decide) q3,
      restore (by decide) (by decide) (by decide) i3,
      regAdvanceSame (r := .x5) t3 32 p4 (by decide), writeFrame f3 .x5 32 p4⟩

end Quic.LowS.RISCV64
