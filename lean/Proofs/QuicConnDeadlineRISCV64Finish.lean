import Proofs.QuicConnDeadlineRISCV64Exit
import Proofs.QuicConnDeadlineGrants
noncomputable section
namespace Quic.ConnDeadline.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 4800000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


theorem total : Total model := by
  intro arg
  let c : Call := arg
  obtain ⟨s,xs,pre,k,eq⟩ := schedule c
  obtain ⟨t,post,abi,frame,zero,value⟩ := exitRun c k
  have whole := Route.append pre post
  rw [← eq] at whole
  exact ⟨t,trace c.g.d.toArgs c.g.d.t.eligible,⟨whole.first,abi.1⟩,whole,rfl,
    traceBound _ _,abi,frame,zero,value⟩

theorem equal : Quic.Baseline.Equal (requirements model) :=
  baseline model wakeEqual total

end Quic.ConnDeadline.RVBody
