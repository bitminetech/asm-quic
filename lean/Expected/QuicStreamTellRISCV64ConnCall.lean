import Expected.QuicStreamTellConnCall
import Expected.QuicStreamTellRISCV64Platform
import Expected.QuicConnHandleRV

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

def connRaw (_l : Load .linuxRV) (s t : RAMMachine) : Prop :=
  (ConnHandle.RISCV64.retireSteps 13).run s = .ok true t

abbrev ConnHandleCall (l : Load .linuxRV) (ctx : ConnHandle.RISCV64.Context)
    (s : RAMMachine) (es : List ConnHandle.Registered.TraceEvent) (t : RAMMachine) :=
  ConnHandleRun ConnHandle.RISCV64.registered l ⟨ctx,s⟩ es ⟨ctx,t⟩

def connWitness (a : Invocation) (s t : RAMMachine) (es : ConnHandleLog) : Prop :=
  ∃ (output : Quic.Baseline.Address) (ctx : ConnHandle.RISCV64.Context), ConnHandleCall (a.calls (connSite .linuxRV)) ctx s es t ∧
    ConnHandle.RISCV64.registered.publicKey (a.calls (connSite .linuxRV)) ⟨ctx,s⟩ =
      connKey .linuxRV a.b a.calls output

def connChildren (a : Invocation) (rest : Children RAMMachine) :=
  withConnHandle rest (connRaw (a.calls (connSite .linuxRV))) (connWitness a)

end Quic.StreamTell.RISCV64
