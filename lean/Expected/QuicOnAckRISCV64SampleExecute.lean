import Expected.QuicOnAckRISCV64AtSample
import Expected.QuicOnAckSampleEffect

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open RTTSample.RISCV64 (expectedTrace Fetched LoadedEntry)
abbrev SampleLog := List RTTSample.TraceEvent

def SampleRun (a : Invocation) (s : RAMMachine) (es : SampleLog) (t : RAMMachine) :=
  ∃ c : RTTSample.RISCV64.Context, c.p = sampleCall a s ∧ c.map = mapping a s ∧
    c.physical = (fun d => a.physical (a.b.connection+d)) ∧
    LoadedEntry (a.calls (Call.sample.index .linuxRV)) c ∧ es = expectedTrace c ∧
    Fetched (a.b.child .rtt) s es t

def sampleChildren (a : Invocation) (rest : Children RAMMachine) : Children RAMMachine where
  Log := Sum SampleLog rest.Log
  run k s t := match k with
    | .rtt => sampleRaw a.b s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .rtt,.inl es => SampleRun a s es t
    | .rtt,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnAck.RISCV64
