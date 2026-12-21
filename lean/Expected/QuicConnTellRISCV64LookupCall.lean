import Expected.QuicConnTellLookupCall
import Expected.QuicConnTellRISCV64Platform
import Expected.QuicStreamAtRV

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

def lookupRaw (_l : Load .linuxRV) (s t : RAMMachine) : Prop :=
  (StreamAt.RISCV64.retireSteps 8).run s = .ok true t

abbrev StreamAtCall (l : Load .linuxRV) (ctx : StreamAt.RISCV64.Context)
    (s : RAMMachine) (es : List StreamAt.Registered.TraceEvent) (t : RAMMachine) :=
  StreamAtRun StreamAt.RISCV64.registered l ⟨ctx,s⟩ es ⟨ctx,t⟩

def lookupWitness (a : Invocation) (s t : RAMMachine) (es : StreamAtLog) : Prop :=
  ∃ (ctx : StreamAt.RISCV64.Context), StreamAtCall (a.calls (lookupSite .linuxRV)) ctx s es t ∧
    StreamAt.RISCV64.registered.publicKey (a.calls (lookupSite .linuxRV)) ⟨ctx,s⟩ =
      lookupKey .linuxRV a.b a.calls

def lookupChildren (a : Invocation) (rest : Children RAMMachine) :=
  withStreamAt rest (lookupRaw (a.calls (lookupSite .linuxRV))) (lookupWitness a)

end Quic.ConnTell.RISCV64
