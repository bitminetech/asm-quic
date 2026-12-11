import Expected.QuicTPIntRISCV64Jumps
import Proofs.QuicTPIntRISCV64Fetch
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.CloseTimer.RISCV64 (jump_link)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def callSiteIndex (stage : Fin 4) : Nat :=
  ([20,30,62,94] : List Nat)[stage.val]

private theorem callSiteBound (stage : Fin 4) : callSiteIndex stage < sites.length := by
  change callSiteIndex stage < 158
  exact (show ∀ i : Fin 4, callSiteIndex i < 158 from by decide +kernel) stage

private abbrev callSite (stage : Fin 4) : Site := sites[callSiteIndex stage]'(callSiteBound stage)

private theorem decodeCall (stage : Fin 4) :
    (callSite stage).offset = callOffset stage ∧
    (callSite stage).decoded = .JAL (callDelta stage,.Regidx 1) := by
  rcases stage with ⟨n,bound⟩
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with h|h|h|h <;> subst n <;> exact ⟨rfl,rfl⟩

private theorem targetCall (base : Address) (stage : Fin 4) :
    callPC base stage + (callDelta stage).signExtend 64 = callTarget base stage := by
  have all : ∀ i : Fin 4, BitVec.ofNat 64 (callOffset i) + (callDelta i).signExtend 64 =
      (if i = 0 then (-0x3e40 : Address) else -0x3e10) := by decide +kernel
  unfold callPC linkedAddress callTarget
  rw [BitVec.add_assoc,all]
  split <;> bv_omega

theorem jumps_equal : JumpsExpected := by
  refine ⟨?_,?_⟩
  · decide +kernel
  · intro mapping s base stage
    dsimp only
    intro atPC aligned targetEven zca landing stepZca granules
    let off := callOffset stage
    let pc := callPC base stage
    let resume := callResume base stage
    let target := callTarget base stage
    let staged := put s .nextPC resume
    let jumped := put (put staged .nextPC target) .x1 resume
    have kind : isRVC (halfword off) = false := by
      have bySite : ∀ n : Fin 4, isRVC (halfword (callOffset n)) = false := by decide +kernel
      exact bySite stage
    have fetched := fetch_from_mapping _ _ _ atPC aligned zca (initialFetchGranules_to_fetchGranules granules)
    change isRVC (halfword (callOffset stage)) = false at kind
    simp only [kind,Bool.false_eq_true,if_false] at fetched
    have decoded := decode_equal s (callSite stage)
      (List.getElem_mem (callSiteBound stage)) zca landing
    obtain ⟨site,opcode⟩ := decodeCall stage
    rw [site,opcode,decode] at decoded
    simp only [kind,Bool.false_eq_true,if_false] at decoded
    have pcStaged : staged.regs.get? .PC = some pc :=
      (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans atPC
    have effect : (executePrologue (.JAL (callDelta stage,.Regidx 1))).run staged =
        .ok (.Retire_Success ()) jumped := by
      change (execute_JAL (callDelta stage) (.Regidx 1)).run staged = _
      have jump := jump_link (callDelta stage) pc resume pcStaged (read_put _ _ _)
        (by rw [targetCall]; exact targetEven) stepZca
      rw [targetCall] at jump
      exact jump
    exact retire_base executePrologue _ _ pc target atPC fetched decoded effect
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x1)).trans (read_put _ _ _))

end Quic.TPInt.RISCV64
