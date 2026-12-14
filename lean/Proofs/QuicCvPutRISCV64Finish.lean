import Proofs.QuicCvPutRISCV64Loop
import Proofs.RISCV64WordRAM
import Proofs.QuicCvPutCopy

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CvPut.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)


theorem exitRun {l s t} (e : Loaded l s) (fr : MachineFrame s t) (ok : Bool)
    (pc : t.regs.get? .PC = some (address l.actualEntry (if ok then 308 else 316))) :
    ∃ u, Executes (events (key l s) (if ok then finish else reject)) t u ∧
      MachineFrame s u ∧ u.regs.get? .PC = some (continuation l) ∧
      liveByte s u = liveByte s t ∧ reg u .x10 = if ok then 0 else 1 := by
  cases ok
  · let u := advance t .x10 1 (address l.actualEntry 320)
    have add : Executes [event l.actualEntry 316] t u :=
      stepAdd e .short rfl fr.1 pc 0 (runZero _ _)
    have fu : MachineFrame s u := fr.advance _ _ _ (by simp [ScratchRegister])
    have ret := stepReturn e .short fu.1 (atAdvance _ _ _ _)
    refine ⟨_,add.append ret,fu.pcs _,atSetPCs _ _,rfl,?_⟩
    simp [u,reg,advance,setPCs,read_put_other,read_put]
  · let u := advance t .x10 0 (address l.actualEntry 312)
    have add : Executes [event l.actualEntry 308] t u :=
      stepAdd e .success rfl fr.1 pc 0 (runZero _ _)
    have fu : MachineFrame s u := fr.advance _ _ _ (by simp [ScratchRegister])
    have ret := stepReturn e .success fu.1 (atAdvance _ _ _ _)
    refine ⟨_,add.append ret,fu.pcs _,atSetPCs _ _,rfl,?_⟩
    simp [u,reg,advance,setPCs,read_put_other,read_put]

theorem unique {pc s xs ys t u} (a : Steps pc s xs t) (b : Steps pc s ys u) :
    xs = ys ∧ t = u := by
  induction a generalizing ys u with
  | returned s ret =>
    cases b with
    | returned => exact ⟨rfl,rfl⟩
    | step no => exact (no ret).elim
  | step no one tail ih =>
    cases b with
    | returned _ ret => exact (no ret).elim
    | step _ other more =>
      obtain ⟨same,rfl⟩ := EStateM.Result.ok.inj (one.symm.trans other)
      obtain rfl := Option.some.inj same
      obtain ⟨rfl,rfl⟩ := ih more
      exact ⟨rfl,rfl⟩

theorem firstReturn {pc s es t} (exec : Executes es s t) (ret : t.regs.get? .PC = some pc)
    (no : ∀ e ∈ es, e.pc ≠ pc) : Steps pc s es t := by
  induction exec with
  | stop => exact .returned _ ret
  | next atPC step tail ih =>
    refine .step (fun eq => no _ (by simp) (Option.some.inj (atPC.symm.trans eq))) step ?_
    exact ih ret (fun e h => no e (by simp [h]))

end Quic.CvPut.RISCV64
