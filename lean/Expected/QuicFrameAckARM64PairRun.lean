import Expected.QuicCvPutARM64
import Expected.QuicFrameAckARM64PairInvoke
import Expected.QuicFrameAckPair
import Init.Data.ByteArray.Lemmas

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.FrameAck.Registered.PairCall (key site)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State} {wire : Wire}

open Quic.Vget (TraceEvent)
def pairRun (a : Invocation os) (s t : Arm64.State) :=
  SetLossTimer.RFC9002.First V2.ARM64.advance
    (fun t => t.pc = resume a.b .extra) s t

def pairWitness (a : Invocation os) (s t : Arm64.State) (es : List Vget.TraceEvent) :=
  ∃ b : V2.ARM64.Call (pairOS os), b.s = s ∧ b.l = pairLoad os (a.calls (site os.profile)) ∧
    V2.Registered.Witness (V2.ARM64.model (pairOS os)) b t es

def pairChildren (a : Invocation os) (rest : Children Arm64.State) :=
  withPair rest (pairRun a) (pairWitness a)

def pairLog (p : Profile) (b : Buffers) (wire : Wire) :=
  V2.ARM64.plan (key p b wire)

end Quic.FrameAck.ARM64
