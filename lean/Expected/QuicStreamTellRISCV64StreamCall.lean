import Expected.QuicStreamTellStreamCall
import Expected.QuicStreamTellRISCV64Platform
import Expected.QuicStreamHandleRVCall

noncomputable section
namespace Quic.StreamTell.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def streamRaw (s t : RAMMachine) : Prop :=
  ∃ first last : RAMMachine,
    (Handle.RISCV64.retireSteps 11).run s = .ok true first ∧
    (Handle.RISCV64.retireSteps 17).run first = .ok true last ∧
    (Handle.RISCV64.retireSteps 3).run last = .ok true t

def streamCall (a : Invocation) (i : Fin 5) (out : Quic.Baseline.Address) (s : RAMMachine) :
    StreamHandle.RISCV64.Call :=
  ⟨s,a.b.child .streamHandle,a.b.arena,a.b.stream,out,childSP .linuxRV a.b,
    continuation (a.calls (streamSite .linuxRV i)),a.physical⟩

def StreamRun (a : Invocation) (inner : Load .linuxRV) (i : Fin 5) (out : Quic.Baseline.Address) (s t : RAMMachine) (es : StreamLog) :=
  ∃ (entry : StreamHandle.RISCV64.Entry (a.calls (streamSite .linuxRV i)) inner (streamCall a i out s))
    (call : StreamHandle.RISCV64.CalleeInterface _ _ _ entry),
    StreamHandle.RISCV64.Invocation inner (streamCall a i out s) call.first es t

def streamChildren (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine) :=
  withStreamHandle rest streamRaw
    (fun s t es => ∃ i out, StreamRun a inner i out s t es)

end Quic.StreamTell.RISCV64
