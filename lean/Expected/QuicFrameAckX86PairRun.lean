import Expected.QuicFrameAckPair
import Expected.QuicFrameAckX86PairInvoke
import Expected.QuicTPIntX86_64PrefixTrace
import Expected.QuicTPIntX86_64Width
import X86.Theorems

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.FrameAck.Registered.PairCall (key site)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {wire : Wire}

open Quic.Vget (TraceEvent)
def pairRun (a : Invocation os) (s t : Cpu) :=
  SetLossTimer.RFC9002.First (V2.X86_64.advance (a.b.child .pair))
    (fun t => t.rip = resume a.b .extra) s t

def pairWitness (a : Invocation os) (s t : Cpu) (es : List TraceEvent) :=
  ∃ b : V2.X86_64.Call (pairOS os), b.s = s ∧ b.l = pairLoad os (a.calls (site os.profile)) ∧
    V2.Registered.Witness (V2.X86_64.model (pairOS os)) b t es

def pairChildren (a : Invocation os) (rest : Children Cpu) :=
  withPair rest (pairRun a) (pairWitness a)

def pairLog (p : Profile) (b : Buffers) (wire : Wire) :=
  V2.X86_64.plan (key p b wire)

end Quic.FrameAck.X86_64
