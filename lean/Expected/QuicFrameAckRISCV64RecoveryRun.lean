import Expected.QuicFrameAckRISCV64RecoveryGrant
import Expected.QuicOnAckRISCV64Machine

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

abbrev RecoveryTrace := Quic.OnAck.RISCV64.Trace

def recoveryChildren (z : Recovery a) : Children RAMMachine where
  Log := RecoveryTrace
  run k s t := k = .recovery ∧ ∃ f : CallFrame a s,
    let env := z.grant s f
    OnAck.Registered.First Quic.OnAck.RISCV64.engine .linuxRV z.b
      (Quic.OnAck.RISCV64.children (z.invokeAt s) env.gone env.detect) s t
  witness k s t log := k = .recovery ∧ ∃ f : CallFrame a s,
    let env := z.grant s f
    OnAck.Registered.Route Quic.OnAck.RISCV64.engine .linuxRV z.b
      (Quic.OnAck.RISCV64.children (z.invokeAt s) env.gone env.detect) log s t

abbrev children (z : Recovery a) := (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a (recoveryChildren z)))))

def recoveryEvent (z : Recovery a) (es : RecoveryTrace) : Observation (children z).Log :=
  .nested .recovery (.inr (.inr (.inr (.inr es))))

variable {s t : RAMMachine}

end Quic.FrameAck.RISCV64
