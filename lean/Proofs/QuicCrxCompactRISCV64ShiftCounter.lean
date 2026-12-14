import Proofs.QuicCrxCompactRISCV64ShiftHead

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem shiftCounter (entry : Entered machine l s) (c : Cursor l s 200)
    (h : Shifting c index (n+1)) (small : n < 4) :
    ∃ t : Cursor l s (if n = 0 then 240 else 208),
      Executes l s [plain l.actualEntry 200, plain l.actualEntry 204] c.cpu t.cpu ∧ Shifting t index n ∧ liveByte s t.cpu = liveByte s c.cpu := by
  let value := BitVec.ofNat 64 n
  let d := c.write .a7 value
  have a : Executes l s [plain l.actualEntry 200] c.cpu d.cpu := by
    have x := c.addi entry (by decide +kernel) (some .a7) .a7 (-1) rfl
    change Executes l s [plain l.actualEntry 200] c.cpu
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
  let next := if n = 0 then 240 else 208
  have b := d.branchAt entry (by decide +kernel) 240 (by decide) (some .a7) none 36 .BEQ
    (.inr (.inr (.inl rfl))) (by change l.actualEntry + 204#64 + 36#64 = l.actualEntry + 240#64; bv_omega) rfl
    next (by simp only [srcValue,branchCond,counter,beq_iff_eq,zero,next])
  refine ⟨d.jump next,chainAppend a b,⟨⟨?_,?_,?_⟩,?_,?_⟩,rfl⟩
  all_goals
    simp (config := {decide := true}) only [Cursor.jumpReg,d,Cursor.getWriteSelf,Cursor.getWriteOther,
      h.space,h.count,h.taken,h.pointer,value]

theorem slotWriteSafe (entry : Entered machine l s) (ctx : Changes l s last)
    (n : Nat) (activeSlot : n < (countWord l s).toNat) (off : Nat) (bound : off ≤ 8)
    (i : Nat) (site : i ∈ offsets) :
    Safe .linuxRV machine.image (machine.byte s) (key l s)
      (writeAt l.actualEntry i (offset (slot l s n) off) 8) := by
  refine ⟨rfl,fetchFits entry i site,?_⟩
  intro e member
  simp only [writeAt, List.mem_singleton] at member
  subst e
  exact ⟨ctx.update.1,ctx.update.2,.inr (.inl (slotFits entry ctx.small n activeSlot off bound .write))⟩

theorem shiftHeadSafe (entry : Entered machine l s) (ctx : Changes l s last) :
    ∀ o ∈ shiftHeadTrace l.actualEntry (key l s).space,
      Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  intro o mem
  simp only [shiftHeadTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact idleSafe entry 176 (by decide +kernel)
  · exact idleSafe entry 180 (by decide +kernel)
  · exact slotReadSafe entry ctx.small 0 ctx.pos 8 (by decide) 184 (by decide +kernel)
  · exact idleSafe entry 188 (by decide +kernel)
  · simpa only [offsetZero,slot] using slotWriteSafe entry ctx 0 ctx.pos 0 (by decide) 192 (by decide +kernel)
  · exact slotWriteSafe entry ctx 0 ctx.pos 8 (by decide) 196 (by decide +kernel)

end Quic.CrxCompact.RISCV64
