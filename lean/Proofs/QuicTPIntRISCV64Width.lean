import Expected.QuicTPIntRISCV64Width
import Proofs.QuicTPIntRISCV64Setup
import Proofs.QuicTPIntRISCV64Jumps
import Proofs.QuicVlenRISCV64

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

private theorem widthPatchStarts (s t : RAMMachine) (physical data : Address)
    (m : s.mem = t.mem) :
    (patchWord s physical data).mem = (patchWord t physical data).mem := by
  exact Quic.Vlen.RISCV64.memory_patchWord_congr s t physical data m

theorem width_equal : WidthExpected := by
  intro s base v mapping setup
  dsimp only
  intro atPC targetEven zca noLanding stepZca bytes c placement
  obtain ⟨presteps,mem,pc,sp,id,value,cap,out,src,dst⟩ := setup_equal s base v setup
  have pcCall : (setupState s base v 6).regs.get? .PC = some (callPC base 0) := pc
  have jump := jumps_equal.2 mapping (setupState s base v 6) base 0
    pcCall atPC targetEven zca noLanding stepZca bytes
  rw [← placement.state] at jump
  let e := placement.entry
  have atBase : c.base = callTarget base 0 := Option.some.inj (e.pc.symm.trans (by
    rw [placement.state]
    exact read_put _ _ _))
  have atLink : c.target = callResume base 0 := Option.some.inj (e.link.symm.trans (by
    rw [placement.state]
    exact (read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC)).trans (read_put _ _ _)))
  have frame (r : Register) (noPC : r ≠ .PC) (noNext : r ≠ .nextPC) (noLink : r ≠ .x1) :
      c.initial.regs.get? r = (setupState s base v 6).regs.get? r := by
    rw [placement.state]
    simp only [afterCall,read_put_other _ _ _ _ noPC,read_put_other _ _ _ _ noNext,
      read_put_other _ _ _ _ noLink]
  have atStack : c.stack = v.frame := Option.some.inj (e.stackReg.symm.trans
    ((frame .x2 (by decide) (by decide) (by decide)).trans sp))
  have atInput : c.input = v.valuePointer := Option.some.inj (e.inputReg.symm.trans
    ((frame .x10 (by decide) (by decide) (by decide)).trans src))
  have atOutput : c.output = v.frame+136 := Option.some.inj (e.outputReg.symm.trans
    ((frame .x11 (by decide) (by decide) (by decide)).trans dst))
  obtain ⟨t,pcs,ran,stepBound⟩ := Quic.Vlen.RISCV64.equal.terminationAndBounds c e
  obtain ⟨status,ret,preserved⟩ := Quic.Vlen.RISCV64.equal.callingConvention c e t pcs ran
  have eventual (r : Register) (p : r ≠ .PC) (n : r ≠ .nextPC) (l : r ≠ .x1)
      (res : r ≠ .x10) (a : r ≠ .x5) (b : r ≠ .x6) :
      t.regs.get? r = (setupState s base v 6).regs.get? r :=
    (preserved r p n res a b).trans (frame r p n l)
  have regsMem : c.initial.mem = s.mem := by
    rw [placement.state]
    exact mem
  have bounded : v.value.toNat < 2^62 := by
    have h : (Quic.Vlen.RISCV64.value c).toNat < 2^62 := e.valueBound
    rwa [placement.value] at h
  have widthVal : (BitVec.ofNat 64 (Quic.Vlen.width (UInt64.ofBitVec (Quic.Vlen.RISCV64.value c)) e.valueBound)) =
      WidthExpected.entryWidth v.value bounded := by
    unfold WidthExpected.entryWidth Quic.TPInt.widthWord
    have eq (x y : Address) (hx : x.toNat < 2^62) (hy : y.toNat < 2^62) (h : x = y) :
        Quic.Vlen.width (UInt64.ofBitVec x) hx = Quic.Vlen.width (UInt64.ofBitVec y) hy := by
      subst y
      rfl
    exact congrArg (BitVec.ofNat 64) (eq _ _ e.valueBound bounded placement.value)
  rw [atLink] at ret
  refine ⟨t,pcs,presteps,jump,ran,stepBound,atBase,atLink,atStack,atInput,atOutput,ret,status,?_,?_,?_,?_,?_,?_⟩
  · exact (eventual .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans sp
  · exact (eventual .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans id
  · exact (eventual .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans value
  · exact (eventual .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans cap
  · exact (eventual .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans out
  · have memEq := Quic.Vlen.RISCV64.equal.referenceOutput c e t pcs ran
    rw [memEq,widthVal]
    exact widthPatchStarts _ _ _ _ regsMem

end Quic.TPInt.RISCV64
