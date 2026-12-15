import Proofs.QuicDropSpaceRecordsSimulation
import Proofs.QuicRecordAtRVBaseline
import Proofs.QuicRingTidyRVRegistered
import Proofs.QuicDropSpaceRecordsRISCV64Init
import Proofs.QuicDropSpaceRecordsRISCV64Return
import Proofs.QuicDropSpaceRecordsRISCV64Cost

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}


theorem simulation (h : Platform g) :
    Registered.Simulation g.a schedule (Route g) (Ready g) (Done g) g.s := by
  refine ⟨Route.append,?_,?_,?_,?_,fun i _ => turnBound g.key i,exitBound g.key⟩
  · obtain ⟨a,path,start⟩ := initialized h.toGrants
    have saves := (save_chain_equal _ _ _ _ _ h.initialSave).1
    exact ⟨a,.append (.setup saves) (.body path),start⟩
  · intro i hi s f
    obtain ⟨t,run,next⟩ := turn h i hi s f
    exact ⟨t,.body run,next⟩
  · intro s f
    obtain ⟨u,path,exit⟩ := lastSteps h f
    obtain ⟨v,steps,done⟩ := exit.returned h.toGrants
    exact ⟨v,.append (.body path) steps,done⟩
  · simp [schedule,saves,initRows]

theorem total : Registered.Total model := by
  intro raw
  let g : Guest := raw.val
  have h : Platform g := raw.property
  obtain ⟨t,path,done,bound⟩ := (simulation h).execute h.valid
  refine ⟨t,schedule.events g.key,⟨⟨path.untilReturn h.toGrants,done.abi.1⟩,
    path,rfl,bound,done.abi,done.frame,done.status,?_,?_⟩⟩
  · change (run g.a.data g.a.raw).2 = 0
    rw [Registered.runCorrect h.valid]
  · intro i hi
    have bytes := done.state i hi
    dsimp only [g,model] at bytes ⊢
    exact bytes

theorem linux_equal : LinuxExpected :=
  Registered.equalOfTotal model ⟨Quic.RecordAt.RISCV64.linux_equal,
    Quic.Space.RISCV64.linux_equal,Quic.RingTidy.Registered.linuxRV64_equal⟩ total

#print axioms linux_equal

end Quic.DropSpaceRecords.RISCV64
