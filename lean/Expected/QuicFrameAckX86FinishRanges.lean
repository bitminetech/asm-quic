import Expected.QuicFrameAckX86RecoveryFinish

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

def completionLog (z : Recovery a) (out : Outcome) (es : RecoveryTrace) :
    List (Observation (children z).Log) :=
  match out with
  | .ack _ _ => recoveryLog z es
  | _ => []

def exitLog (z : Recovery a) (x : Packet) : RangeExit → List (Observation (children z).Log)
  | .short => (failedShort os a.b).map Observation.step
  | .invalid _ => (failedRange os a.b).map Observation.step
  | .complete _ _ wire =>
    ecnLog a x wire (spaceChildren a (singleChildren a (pairChildren a (recoveryChildren z)))) ++
      match (if x.ecn then decodeECN wire else some wire) with
      | none => (failedShort os a.b).map Observation.step
      | some _ => []

variable {x : Packet} {wire : Wire}

end Quic.FrameAck.X86_64
