import Expected.QuicOnAckARM64AtSample
import Expected.QuicOnAckSampleEffect

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {a : Invocation os}

variable {s : Arm64.State}

open RTTSample.ARM64 (expectedTrace Fetched LoadedEntry)
abbrev SampleLog := List RTTSample.TraceEvent

def SampleRun (a : Invocation os) (s : Arm64.State) (es : SampleLog) (t : Arm64.State) :=
  LoadedEntry (sampleOS os) (sampleLoad (a.calls (Call.sample.index os.profile))) s ∧
    es = expectedTrace (a.b.child .rtt) s ∧
    Fetched (RTTSample.ARM64.program (a.b.child .rtt)) s es t

def sampleChildren (a : Invocation os) (rest : Children Arm64.State) : Children Arm64.State where
  Log := Sum SampleLog rest.Log
  run k s t := match k with
    | .rtt => sampleRaw a.b s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .rtt,.inl es => SampleRun a s es t
    | .rtt,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnAck.ARM64
