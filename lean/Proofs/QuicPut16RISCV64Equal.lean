import Requirements.QuicPut16RISCV64Equal
import Proofs.QuicPut16RISCV64Entry

noncomputable section
namespace Quic.Put16.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

theorem execution : Execution := by
  intro c
  exact scopedCall c.state c.pc c.input c.output c.physical0 c.physical1 c.target
    c.mapping c.footprint c.scope c.entry

theorem reference_guarantee : ReferenceGuarantee := by
  intro c
  have diff : c.physical0.toNat ≠ c.physical1.toNat := by
    intro h
    exact c.entry.distinctOutput (BitVec.toNat_inj.mp h)
  have mem := (expectedState_result c.state c.pc
    ((mappedBytes c.mapping c.input 4).zeroExtend 64)
    ((mappedBytes c.mapping c.input 1).zeroExtend 64) c.physical0 c.physical1 c.target).2.2
  have at0 : (final c).mem[c.physical0.toNat]? = some
      (((mappedBytes c.mapping c.input 4).zeroExtend 64 >>> 8).truncate 8) := by
    change (expectedState c.state c.pc ((mappedBytes c.mapping c.input 4).zeroExtend 64)
      ((mappedBytes c.mapping c.input 1).zeroExtend 64) c.physical0 c.physical1 c.target).mem[_]? = _
    rw [mem, Std.ExtHashMap.getElem?_insert]
    simp [Ne.symm diff]
  have at1 : (final c).mem[c.physical1.toNat]? = some
      (((mappedBytes c.mapping c.input 1).zeroExtend 64).truncate 8) := by
    change (expectedState c.state c.pc ((mappedBytes c.mapping c.input 4).zeroExtend 64)
      ((mappedBytes c.mapping c.input 1).zeroExtend 64) c.physical0 c.physical1 c.target).mem[_]? = _
    rw [mem]
    simp
  have ref := store_operands_match_reference c.mapping c.input
  have ref' := congrArg (List.map UInt8.toBitVec) ref
  simp only [List.map_cons, List.map_nil, UInt8.toBitVec_ofNat', BitVec.ofNat_toNat] at ref'
  simpa only [outputBytes, at0, at1, Option.getD_some, value] using ref'.symm

theorem prior_independent : PriorIndependent := by
  intro a b same
  rw [reference_guarantee a, reference_guarantee b, same]

theorem frame_guarantee : FrameGuarantee := by
  intro c index h0 h1
  have mem := (expectedState_result c.state c.pc
    ((mappedBytes c.mapping c.input 4).zeroExtend 64)
    ((mappedBytes c.mapping c.input 1).zeroExtend 64) c.physical0 c.physical1 c.target).2.2
  simp [final, mem, Std.ExtHashMap.getElem?_insert, Ne.symm h0, Ne.symm h1]

theorem call_guarantee : CallGuarantee := by
  intro c
  have result := expectedState_result c.state c.pc
    ((mappedBytes c.mapping c.input 4).zeroExtend 64)
    ((mappedBytes c.mapping c.input 1).zeroExtend 64) c.physical0 c.physical1 c.target
  refine ⟨result.2.1, result.1, ?_⟩
  intro reg hpc hnext hx10 hx12
  simp [final, expectedState, afterLoad32, afterShift8, afterStore0, afterLoad8,
    afterStore1, afterZero, afterReturn, Quic.RISCV64.LinuxRAM.put,
    Quic.RISCV64.LinuxRAM.patchRAM, Std.ExtDHashMap.get?_insert,
    Ne.symm hpc, Ne.symm hnext, Ne.symm hx10, Ne.symm hx12]

theorem public_trace : PublicTrace := by
  intro a b eq
  rcases eq with ⟨hpc, hi, ho⟩
  simp [observations, hpc, hi, ho]

theorem coverage : Coverage := by unfold Coverage; decide +kernel

theorem equal : EqualExpected := by
  exact ⟨call_guarantee, frame_guarantee, reference_guarantee, prior_independent,
    call_guarantee, reference_guarantee, frame_guarantee, frame_guarantee,
    frame_guarantee, frame_guarantee, frame_guarantee, frame_guarantee,
    frame_guarantee, call_guarantee, call_guarantee, frame_guarantee,
    execution, execution, execution, public_trace, public_trace, public_trace,
    coverage, reference_guarantee, coverage, frame_guarantee, frame_guarantee,
    frame_guarantee, call_guarantee⟩

#print axioms equal
end Quic.Put16.RISCV64
