import Proofs.QuicConnDeadlineARM64Exit
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)


theorem total (os : OS) : Total (model os) := by
  intro arg
  let c : Call os := arg
  obtain ⟨s,xs,pre,k,eq⟩ := schedule c
  obtain ⟨t,post,abi,frame,zero,value⟩ := exitRun c k
  have whole := Route.append pre post
  rw [← eq] at whole
  exact ⟨t,trace os c.d.toArgs c.d.t.eligible,⟨whole.first,abi.2.1⟩,whole,rfl,
    traceBound os _ _,abi,frame,congrArg some zero,value⟩

theorem equal (os : OS) : Quic.Baseline.Equal (requirements (model os)) :=
  baseline (model os) (wakeEqual os) (total os)

end Quic.ConnDeadline.ARM64
