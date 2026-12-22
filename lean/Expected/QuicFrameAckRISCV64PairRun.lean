import Expected.QuicFrameAckRISCV64PairLease

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.FrameAck.Registered
open Quic.V2.RISCV64 (Grants)
set_option maxRecDepth 50000
set_option maxHeartbeats 600000
variable {a : Invocation} {s t : RAMMachine} {wire : Wire}

def pairRun (a : Invocation) (s t : RAMMachine) :=
  SetLossTimer.RFC9002.First (V2.RISCV64.advance (pairGuest a s)) (V2.RISCV64.stop (pairGuest a s)) s t

def pairWitness (a : Invocation) (s t : RAMMachine) (es : List Vget.TraceEvent) :=
  ∃ g : Grants (pairGuest a s), V2.Registered.Witness V2.RISCV64.model ⟨pairGuest a s,g⟩ t es

def pairChildren (a : Invocation) (rest : Children RAMMachine) :=
  withPair rest (pairRun a) (pairWitness a)

def pairLog (b : Buffers) (wire : Wire) := V2.RISCV64.plan (PairCall.key .linuxRV b wire)

end Quic.FrameAck.RISCV64
