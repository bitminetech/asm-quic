import Expected.QuicTPIntRISCV64WriterCall
import Proofs.QuicTPIntRISCV64WriterSetup
import Proofs.QuicTPIntRISCV64Jumps
import Proofs.QuicVputRISCV64
import Proofs.QuicVputReference

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem writer_call_equal : WriterCallExpected := by
  intro s base stage v mapping setup
  dsimp only
  intro atPC targetEven zca noLanding stepZca bytes c placement
  obtain ⟨steps,pc,arg0,arg1,arg2,stack,kept,_⟩ := writer_setup_equal s base stage v setup
  let q := writerState s base stage v 7
  let i := writerCallIndex stage
  have jump := jumps_equal.2 mapping q base i pc atPC targetEven zca noLanding stepZca bytes
  rw [← placement.state] at jump
  let e := placement.entry
  have atBase : c.base = callTarget base i := Option.some.inj (e.pc.symm.trans (by
    rw [placement.state]
    exact read_put _ _ _))
  have atLink : c.target = callResume base i := Option.some.inj (e.link.symm.trans (by
    rw [placement.state]
    exact (read_put_other _ _ _ _ (by decide : Register.x1 ≠ .PC)).trans (read_put _ _ _)))
  have preserved (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (lr : r ≠ .x1) :
      c.initial.regs.get? r = q.regs.get? r := by
    rw [placement.state]
    simp only [afterCall,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,
      read_put_other _ _ _ _ lr] <;> rfl
  have atStack : c.stack = v.sp := Option.some.inj (e.stackReg.symm.trans
    ((preserved .x2 (by decide) (by decide) (by decide)).trans stack))
  have atInput : c.input = v.sp+144 := Option.some.inj (e.inputReg.symm.trans
    ((preserved .x10 (by decide) (by decide) (by decide)).trans arg0))
  have atCap : c.capacity = v.sp+152 := Option.some.inj (e.capacityReg.symm.trans
    ((preserved .x11 (by decide) (by decide) (by decide)).trans arg1))
  have atOut : c.output = v.sp+160 := Option.some.inj (e.outputReg.symm.trans
    ((preserved .x12 (by decide) (by decide) (by decide)).trans arg2))
  obtain ⟨t,trace,ran⟩ := Quic.Vput.RISCV64.equal.terminationAndBounds c e
  obtain ⟨returned,frame⟩ := Quic.Vput.RISCV64.equal.callingConvention c e t trace ran
  have result := Quic.Vput.RISCV64.equal.referenceOutput c e t trace ran
  have valid : v.value.toNat < 2^62 := by
    have h : (Quic.Vput.RISCV64.value c).toNat < 2^62 := e.valueBound
    rwa [placement.value] at h
  let wire := Quic.Vput.encode (UInt64.ofBitVec v.value) valid
  have enough : Quic.Vput.widthClass (Quic.Vput.RISCV64.value c) ≤ (Quic.Vput.RISCV64.available c).toNat := by
    rw [placement.capacity]
    unfold Quic.Vput.widthClass
    split
    · decide
    · split
      · decide
      · split <;> decide
  have same : Quic.Vput.encode (UInt64.ofBitVec (Quic.Vput.RISCV64.value c)) e.valueBound = wire := by
    have valEq (x y : Address) (hx : x.toNat < 2^62) (hy : y.toNat < 2^62) (h : x = y) :
        Quic.Vput.encode (UInt64.ofBitVec x) hx = Quic.Vput.encode (UInt64.ofBitVec y) hy := by
      subst y
      rfl
    exact valEq _ _ e.valueBound valid placement.value
  rw [Quic.Vput.result_cases] at result
  have fits : Quic.Vput.fits (Quic.Vput.RISCV64.value c) (Quic.Vput.RISCV64.available c) = true := by
    simp [Quic.Vput.fits,enough]
  simp only [fits,if_true] at result
  have reference : t.regs.get? .x10 = some 0 ∧
      (∀ j < 8, t.mem[(c.physical+BitVec.ofNat 64 j).toNat]? =
        some ((BitVec.ofNat 64 wire.length >>> (8*j)).setWidth 8)) ∧
      (∀ j (h : j < wire.length), t.mem[(Quic.Vput.wireAddress c.physical j).toNat]? =
        some wire[j].toBitVec) := by
    rw [← same,Quic.Vput.encode_loopBytes]
    exact result
  have len : wire.length = Quic.Vput.widthClass (Quic.Vput.RISCV64.value c) := by
    rw [← same,Quic.Vput.encode_loopBytes,Quic.Vput.loopBytes_length]
  refine ⟨t,trace,steps,jump,ran,atBase,atLink,atStack,atInput,atCap,atOut,returned.trans
    (congrArg some atLink),reference.1,reference.2.1,reference.2.2,?_,?_⟩
  · intro p outside
    rw [len] at outside
    exact Quic.Vput.RISCV64.equal.memoryBounds c e t trace ran p outside
  · intro r pc next lr a0 a1 a2 a3 a4 a5
    exact (frame r pc next a0 a3 a4 a5).trans ((preserved r pc next lr).trans (kept r pc next a0 a1 a2))

end Quic.TPInt.RISCV64
