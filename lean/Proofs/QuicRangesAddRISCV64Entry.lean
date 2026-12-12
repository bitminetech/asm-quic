import Proofs.QuicRangesAddRISCV64Retire

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

private theorem request_capacity_address {load : Load .linuxRV} {c : Invocation}
    (loans : Loans .linuxRV image (bytes c c.state) (layout load c)) :
    (c.request+16#64).toNat = c.request.toNat + 16 ∧ (c.request+16#64).toNat+8 ≤ 2^64 := by
  have extent := loans.request
  change c.request.toNat + 24 ≤ 2^64 at extent
  have address : (c.request+16#64).toNat = c.request.toNat + 16 := by
    rw [BitVec.toNat_add, show (16#64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega : c.request.toNat + 16 < 2^64)]
  exact ⟨address, by rw [address]; omega⟩

theorem reject_at_238 (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (input : Entered registered load c) (live : stable c s)
    (pc : s.regs.get? .PC = some (atOffset load.actualEntry 238)) :
    ∃ t, Chain (transition load) s [siteObs load 238 2, siteObs load 240 2] t ∧
      registered.complete load c t ∧ stable c t ∧ registered.status t = 2 ∧ bytes c t = bytes c s := by
  let u := advance load s 238 2 .a0 2
  let t := returnState load u 240 2
  have first : transition load s (siteObs load 238 2) u := by
    exact step_addi input.1 input.2 live (by decide +kernel) pc 2 (.Regidx 0) .a0 0 rfl
      (read_zero _)
  have uLive : stable c u := advance_live live 238 2 .a0 2
  have second := step_ret input.1 input.2 uLive (by decide +kernel : 240 ∈ offsets)
    (advance_pc load s 238 2 .a0 2) rfl
  refine ⟨t, .next first (.next second (.nil _)), return_pc _ _ _ _, return_live uLive _ _, ?_, ?_⟩
  · change (ScratchGPR.get t .a0).getD 0 = 2
    rw [return_reg, advance_reg]
    rfl
  · rw [return_bytes, advance_data]

set_option maxHeartbeats 1200000 in
/-- A capacity outside the two supported fixed lists rejects through the linked return. -/
theorem unsupported_capacity (load : Load .linuxRV) (c : Invocation)
    (input : Entered registered load c)
    (unsupported : ¬ RangesRemove.supportedCapacity
      (requestAt (bytes c c.state) c.request.toNat).capacity) :
    ∃ trace t, Runs registered load c trace t ∧ registered.complete load c t ∧
      registered.abi load c t ∧ registered.status t = 2 ∧
      registered.after c t = registered.before c ∧ trace.length = 7 := by
  let s := c.state
  let capacity := readWord (bytes c s) (c.request.toNat + 16)
  have initialLive : stable c s := frame_refl _ _
  have initialPC : s.regs.get? .PC = some (atOffset load.actualEntry 0) := by
    simpa [atOffset] using input.1.pc
  have capacityFour : capacity ≠ 4 := by
    intro eq
    apply unsupported
    apply Or.inl
    change capacity.toNat = 4
    rw [eq]
    rfl
  have capacitySix : capacity ≠ 6 := by
    intro eq
    apply unsupported
    apply Or.inr
    change capacity.toNat = 6
    rw [eq]
    rfl
  let u := advance load s 0 4 .a6 capacity
  have entry : transition load s (siteObs load 0 4 [⟨.read, c.request+16#64, 8⟩]) u := by
    have staged := stage_live (load := load) initialLive 0 4
    have grant : readGrant c (stage load s 0 4) (c.request+16#64) 8 :=
      input.1.requestReads _ 16 staged (by decide)
    have access := request_capacity_address input.2
    have step := step_load_word input.1 input.2 initialLive (by decide +kernel : 0 ∈ offsets)
      initialPC 16 .a1 .a6 c.request rfl input.1.args.2 grant access.2
    change transition load s (siteObs load 0 4 [⟨.read, c.request+16#64, 8⟩])
      (advance load s 0 4 .a6 (readWord (bytes c s) (c.request+16#64).toNat)) at step
    rw [access.1] at step
    exact step
  let v := advance load u 4 2 .a7 4
  have uLive : stable c u := advance_live initialLive 0 4 .a6 capacity
  have li4 : transition load u (siteObs load 4 2) v :=
    step_addi input.1 input.2 uLive (by decide +kernel) (advance_pc _ _ _ _ _ _)
      4 (.Regidx 0) .a7 0 rfl (read_zero _)
  have vLive : stable c v := advance_live uLive 4 2 .a7 4
  have vCap : ScratchGPR.get v .a6 = some capacity := by
    rw [advance_other _ _ _ _ _ _ _ (by decide), advance_reg]
  let w := branchState load v 6 4 16 false
  have br4 : transition load v (siteObs load 6 4) w := by
    have checked := step_branch (dest := 16) input.1 input.2 vLive (by decide +kernel : 6 ∈ offsets)
      (advance_pc load u 4 2 .a7 4) 10 .a6 .a7 capacity 4 .BEQ (by simp) rfl vCap
      (advance_reg load u 4 2 .a7 4) (by decide) (by decide)
    have flag : branchCond capacity 4 .BEQ = false := by simpa [branchCond] using capacityFour
    rw [flag] at checked
    exact checked
  have wLive : stable c w := branch_live vLive 6 4 16 false
  let x := advance load w 10 2 .a7 6
  have li6 : transition load w (siteObs load 10 2) x :=
    step_addi input.1 input.2 wLive (by decide +kernel) (branch_pc load v 6 4 16 false)
      6 (.Regidx 0) .a7 0 rfl (read_zero _)
  have xLive : stable c x := advance_live wLive 10 2 .a7 6
  have xCap : ScratchGPR.get x .a6 = some capacity := by
    rw [advance_other _ _ _ _ _ _ _ (by decide), branch_reg]
    exact vCap
  let y := branchState load x 12 4 238 true
  have br6 : transition load x (siteObs load 12 4) y := by
    have checked := step_branch (dest := 238) input.1 input.2 xLive (by decide +kernel : 12 ∈ offsets)
      (advance_pc load w 10 2 .a7 6) 226 .a6 .a7 capacity 6 .BNE (by simp) rfl xCap
      (advance_reg load w 10 2 .a7 6) (by decide) (by decide)
    have flag : branchCond capacity 6 .BNE = true := by simpa [branchCond] using capacitySix
    rw [flag] at checked
    exact checked
  have yLive : stable c y := branch_live xLive 12 4 238 true
  obtain ⟨t, tail, done, tLive, status, unchanged⟩ :=
    reject_at_238 load c y input yLive (branch_pc load x 12 4 238 true)
  refine ⟨_, t, .next entry (.next li4 (.next br4 (.next li6 (.next br6 tail)))),
    done, ⟨done, tLive⟩, status, ?_, rfl⟩
  change bytes c t = bytes c s
  rw [unchanged, branch_bytes, advance_data, branch_bytes, advance_data, advance_data]

end Quic.RangesAdd.RISCV64
