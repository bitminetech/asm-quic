import Proofs.QuicStreamLostRISCV64Kind
noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open RangesAdd.RISCV64 (registered registered_with_status transition_deterministic transition_terminal)
open RangesAdd.Registered (complete_unique)
open Quic.CrxTouches.Registered (Obs)

theorem rawZero {es : List Obs}
    (r : ChildResult c.g.d registered (child c s) es t) :
    t.regs.get? .x10 = some 0 := by
  obtain ⟨u,run,done,_,present,_⟩ := registered_with_status _ _ r.entered
  have eq := (complete_unique (step := registered.step c.g.d.childLoad (child c s))
    (done := registered.complete c.g.d.childLoad (child c s))
    transition_deterministic (fun _ h _ _ => transition_terminal h) run done r.run r.done).2
  subst u
  have status : (t.regs.get? .x10).getD 0 = 0 := r.zero
  cases hit : t.regs.get? .x10 with
  | none => rw [hit] at present;contradiction
  | some x => rw [hit] at status;exact congrArg some status

end Quic.StreamLoss.RVBody
