import Expected.QuicOnAckSampleEffect
import Expected.QuicOnAckX86AtSample

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {a : Invocation os}

variable {s : Cpu}

open RTTSample.X86_64 (expectedTrace Fetched LoadedEntry)
abbrev SampleLog := List RTTSample.TraceEvent

def SampleRun (a : Invocation os) (s : Cpu) (es : SampleLog) (t : Cpu) :=
  LoadedEntry (sampleOS os) (sampleLoad (a.calls (Call.sample.index os.profile))) s ∧
    es = expectedTrace (a.b.child .rtt) s ∧
    Fetched (a.b.child .rtt) s es t

def sampleChildren (a : Invocation os) (rest : Children Cpu) : Children Cpu where
  Log := Sum SampleLog rest.Log
  run k s t := match k with
    | .rtt => sampleRaw a.b s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .rtt,.inl es => SampleRun a s es t
    | .rtt,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.OnAck.X86_64
