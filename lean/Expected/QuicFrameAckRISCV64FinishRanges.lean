import Expected.QuicFrameAckRISCV64RecoveryFinish

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {a : Invocation}

open Quic.RISCV64.WordRAM

def completionLog (z : Recovery a) (out : Outcome) (es : RecoveryTrace) :
    List (Observation (children z).Log) :=
  match out with
  | .ack _ _ => recoveryLog z es
  | _ => []

def exitLog (z : Recovery a) (x : Packet) : RangeExit → List (Observation (children z).Log)
  | .short => (failedShort a.b).map Observation.step
  | .invalid _ => (failedRange a.b).map Observation.step
  | .complete _ _ wire =>
    ecnLog a x wire (spaceChildren a (singleChildren a (pairChildren a (recoveryChildren z)))) ++
      match (if x.ecn then decodeECN wire else some wire) with
      | none => (failedShort a.b).map Observation.step
      | some _ => []

variable {x : Packet} {wire : Wire}

end Quic.FrameAck.RISCV64
