import Proofs.QuicSetLossTimerRFCRISCV64Passive
import Expected.QuicSetLossTimerRFCRISCV64Scalar
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.CloseTimer.RISCV64 (decodeRegister add_immediate)

set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

private theorem scalarIndex (i : Fin 33) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
    i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
    i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
    i = 32 := by
  have bounds := i.isLt
  simp only [Fin.ext_iff]
  omega

local macro "split_scalar" i:ident : tactic =>
  `(tactic| rcases scalarIndex $i with
      a | a | a | a | a | a | a | a | a | a | a | a | a | a | a | a | a |
      a | a | a | a | a | a | a | a | a | a | a | a | a | a | a | a <;> subst $i)

private def encoded (spec : ScalarSite) : instruction :=
  match spec.kind with
  | .move => .C_MV (.Regidx spec.destination, .Regidx spec.left)
  | .sum => .C_ADD (.Regidx spec.destination, .Regidx spec.right)
  | .literal => .C_LI (spec.immediate.setWidth 6, .Regidx spec.destination)
  | .increment => .C_ADDI (spec.immediate.setWidth 6, .Regidx spec.destination)
  | .pointer => .C_ADDI4SPN (.Cregidx ((spec.destination - 8).setWidth 3),
      (spec.immediate >>> 2).setWidth 8)

private def expanded (spec : ScalarSite) : SailM ExecutionResult :=
  match spec.kind with
  | .move => execute_RTYPE (.Regidx spec.left) (.Regidx spec.right) (.Regidx spec.destination) .ADD
  | .sum =>
    execute_RTYPE (.Regidx spec.right) (.Regidx spec.left) (.Regidx spec.destination) .ADD
  | _ => execute_ITYPE spec.immediate (.Regidx spec.left) (.Regidx spec.destination) .ADDI

private theorem effectInstruction (i : Fin 33) : execute (encoded (scalarSite i)) = expanded (scalarSite i) := by
  split_scalar i <;> rfl

private theorem writeAssigned (i : Fin 33) (s : RAMMachine) (value : Word) :
    (wX_bits (.Regidx (scalarSite i).destination) value).run s =
      .ok () (assigned (scalarSite i) s value) := by
  split_scalar i <;> rfl

theorem scalar_equal : ScalarExpected := by
  intro mapping base lhs rhs s i spec pc next stage atPC left right aligned feature grant
  let value := scalarValue spec lhs rhs
  let after := assigned spec stage value
  let t := put after .PC next
  have write : (wX_bits (.Regidx spec.destination) value).run stage = .ok () after :=
    writeAssigned i stage value
  have sumEffect (rs1 rs2 : regidx) (a b : Word) (h : value = a + b)
      (first : (rX_bits rs1).run stage = .ok a stage)
      (second : (rX_bits rs2).run stage = .ok b stage) :
      (execute_RTYPE rs2 rs1 (.Regidx spec.destination) .ADD).run stage =
        .ok (.Retire_Success ()) after := by
    simp only [execute_RTYPE, run_bind, first, second, run_pure]
    rw [← h, write]
    rfl
  have addEffect (h : value = lhs + spec.immediate.signExtend 64) :
      (execute_ITYPE spec.immediate (.Regidx spec.left) (.Regidx spec.destination) .ADDI).run stage =
        .ok (.Retire_Success ()) after := by
    refine add_immediate _ _ _ lhs left ?_
    change (wX_bits (.Regidx spec.destination) (lhs + spec.immediate.signExtend 64)).run stage = _
    rw [← h]
    exact write
  have effect : (execute (encoded spec)).run stage = .ok (.Retire_Success ()) after := by
    rw [effectInstruction i]
    change (expanded spec).run stage = _
    cases k : spec.kind <;> simp only [expanded, k]
    · have reg : spec.right = 0 := by
        split_scalar i <;> first | rfl | contradiction
      have zero : rhs = 0 := by
        rw [reg] at right
        exact (EStateM.Result.ok.inj right).1.symm
      exact sumEffect _ _ rhs lhs (by simp [value, scalarValue, k, zero]) right left
    · exact sumEffect _ _ lhs rhs (by simp [value, scalarValue, k]) left right
    · exact addEffect (by simp [value, scalarValue, k])
    · exact addEffect (by simp [value, scalarValue, k])
    · exact addEffect (by simp [value, scalarValue, k])
  have atNext : after.regs.get? .nextPC = some next := by
    split_scalar i <;>
      exact (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ _)).trans (read_put _ _ _)
  have compressed : isRVC (halfword spec.site) = true := by split_scalar i <;> decide
  have fetched := fetch_from_mapping pc (halfword spec.site) (halfword (spec.site + 2)) atPC
    aligned feature (initialFetchGranules_to_fetchGranules grant)
  rw [if_pos compressed] at fetched
  have decoded : (encdec_compressed_backwards (halfword spec.site)).run s = .ok (encoded spec) s := by
    unfold spec
    split_scalar i <;>
      unfold encdec_compressed_backwards <;>
      simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, feature,
        ↓reduceIte] <;> rfl
  have obs : observe base s = some (pc, none, none) := by
    unfold observe
    rw [atPC]
    have delta : (pc - base).toNat = spec.site := Quic.CloseTimer.RISCV64.delta base spec.site (by
      split_scalar i <;> decide)
    simp only [bind, Option.bind, delta]
    split_scalar i <;> rfl
  exact ⟨t, .next obs (retire_compressed execute _ (encoded spec) pc next atPC fetched decoded effect atNext)
    (by apply Unchanged.putReg (by decide); unfold after assigned; split <;> keepRegisters) (.done t), rfl⟩

end Quic.SetLossTimer.RFC9002.RISCV64
