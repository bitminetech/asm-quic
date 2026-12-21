import Proofs.QuicStreamTellConn
import Expected.QuicStreamTellRISCV64ConnCall
import Proofs.QuicConnHandleRV

noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000



variable {l : Load .linuxRV} {s t u : RAMMachine}

theorem connUnique (first : connRaw l s t) (second : connRaw l s u) : t = u :=
  by
    unfold connRaw at first second
    rw [first] at second
    cases second
    rfl

theorem connTotal {ctx : ConnHandle.RISCV64.Context} (start : ConnHandle.RISCV64.Entry l ⟨ctx,s⟩) :
    ∃ es t, ConnHandleCall l ctx s es t ∧ connRaw l s t := by
  obtain ⟨es,⟨c,t⟩,run⟩ := ConnHandleRun.total (l := l) (s := ⟨ctx,s⟩)
    (m := ConnHandle.RISCV64.registered) ConnHandle.RISCV64.linux_equal start
  have eq : c = ctx := run.ran.1
  subst c
  exact ⟨es,t,run,run.ran.2.1⟩

end Quic.StreamTell.RISCV64
