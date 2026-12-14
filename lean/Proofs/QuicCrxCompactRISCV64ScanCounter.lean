import Proofs.QuicCrxCompactRISCV64ScanReference

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

structure Scan (c : Cursor l s i) (index remaining : Nat) : Prop
    extends AtEnd c (highWord l s index) where
  pointer : G.a6.get c.cpu = slot l s index
  counter : G.a7.get c.cpu = BitVec.ofNat 64 remaining

theorem scanStart (entry : Entered machine l s) (c : Cursor l s 56) (h : Head c) :
    ∃ t : Cursor l s 60, Executes l s [plain l.actualEntry 56] c.cpu t.cpu ∧
      Scan t 0 (countWord l s).toNat := by
  let d := c.write .a7 (countWord l s)
  have a : Executes l s [plain l.actualEntry 56] c.cpu d.cpu := by
    have x := c.addi entry (by decide +kernel) (some .a2) .a7 0 rfl
    change Executes l s [plain l.actualEntry 56] c.cpu (c.write .a7 (G.a2.get c.cpu + 0#64)).cpu at x
    rw [h.count, BitVec.add_zero] at x
    exact x
  refine ⟨d,a,⟨⟨⟨h.unchanged,?_,?_,?_,?_,?_⟩,?_⟩,?_,?_⟩⟩
  all_goals
    simp (config := {decide := true}) only [d,Cursor.getWriteSelf,Cursor.getWriteOther,
      h.space,h.block,h.count,h.base,h.taken,h.high,h.ptr,BitVec.ofNat_toNat]
  rfl

theorem scanCounter (entry : Entered machine l s) (c : Cursor l s 60)
    (h : Scan c index (n+1)) (small : n < 4) :
    ∃ t : Cursor l s (if n = 0 then 92 else 68),
      Executes l s [plain l.actualEntry 60, plain l.actualEntry 64] c.cpu t.cpu ∧ Scan t index n := by
  let value := BitVec.ofNat 64 n
  let d := c.write .a7 value
  have a : Executes l s [plain l.actualEntry 60] c.cpu d.cpu := by
    have x := c.addi entry (by decide +kernel) (some .a7) .a7 (-1) rfl
    change Executes l s [plain l.actualEntry 60] c.cpu
      (c.write .a7 (G.a7.get c.cpu + (-1#64))).cpu at x
    have dec : G.a7.get c.cpu + (-1#64) = value := by
      rw [h.counter,BitVec.ofNat_add]
      unfold value
      bv_omega
    rw [dec] at x
    exact x
  have counter : G.a7.get d.cpu = value := c.getWriteSelf _ _
  have zero : value = 0 ↔ n = 0 := by
    constructor
    · intro he
      have hv := congrArg BitVec.toNat he
      simp only [value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega)] at hv
      exact hv
    · intro he; unfold value; rw [he]; rfl
  let next := if n = 0 then 92 else 68
  have b := d.branchAt entry (by decide +kernel) 92 (by decide) (some .a7) none 28 .BEQ
    (.inr (.inr (.inl rfl))) (by change l.actualEntry + 64#64 + 28#64 = l.actualEntry + 92#64; bv_omega) rfl
    next (by simp only [srcValue,branchCond,counter,beq_iff_eq,zero,next])
  refine ⟨d.jump next,chainAppend a b,⟨⟨⟨h.unchanged,?_,?_,?_,?_,?_⟩,?_⟩,?_,?_⟩⟩
  all_goals
    simp (config := {decide := true}) only [Cursor.jumpReg,d,Cursor.getWriteSelf,Cursor.getWriteOther,
      h.space,h.block,h.count,h.base,h.taken,h.high,h.pointer,value]

end Quic.CrxCompact.RISCV64
