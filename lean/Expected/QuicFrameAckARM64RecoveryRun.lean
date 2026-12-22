import Expected.QuicFrameAckARM64RecoveryGrant
import Expected.QuicOnAckARM64Machine

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

abbrev RecoveryTrace := Quic.OnAck.ARM64.Trace

def recoveryChildren (z : Recovery a) : Children Arm64.State where
  Log := RecoveryTrace
  run k s t := k = .recovery ∧ ∃ f : Framed a s,
    let env := z.grant s f
    OnAck.Registered.First Quic.OnAck.ARM64.engine os.profile z.b
      (Quic.OnAck.ARM64.children (z.invokeAt s) env.gone env.detect) s t
  witness k s t log := k = .recovery ∧ ∃ f : Framed a s,
    let env := z.grant s f
    OnAck.Registered.Route Quic.OnAck.ARM64.engine os.profile z.b
      (Quic.OnAck.ARM64.children (z.invokeAt s) env.gone env.detect) log s t

abbrev children (z : Recovery a) := (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a (recoveryChildren z)))))

def recoveryEvent (z : Recovery a) (es : RecoveryTrace) : Observation (children z).Log :=
  .nested .recovery (.inr (.inr (.inr (.inr es))))

variable {s t : Arm64.State}

end Quic.FrameAck.ARM64
