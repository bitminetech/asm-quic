import Proofs.QuicConnTellLookup
import Expected.QuicConnTellRISCV64LookupCall
import Proofs.QuicStreamAtRV

noncomputable section
namespace Quic.ConnTell.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamAt.Registered (TraceEvent)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000



variable {l : Load .linuxRV} {s t u : RAMMachine}

theorem lookupUnique (first : lookupRaw l s t) (second : lookupRaw l s u) : t = u :=
  by
    unfold lookupRaw at first second
    rw [first] at second
    cases second
    rfl

theorem lookupTotal {ctx : StreamAt.RISCV64.Context} (start : StreamAt.RISCV64.Entry l ⟨ctx,s⟩) :
    ∃ es t, StreamAtCall l ctx s es t ∧ lookupRaw l s t := by
  obtain ⟨es,⟨c,t⟩,run⟩ := StreamAtRun.total (l := l) (s := ⟨ctx,s⟩)
    (m := StreamAt.RISCV64.registered) StreamAt.RISCV64.linux_equal start
  have eq : c = ctx := run.ran.1
  subst c
  exact ⟨es,t,run,run.ran.2.1⟩

end Quic.ConnTell.RISCV64
