import Expected.QuicFrameAckX86RecoveryGrant
import Expected.QuicOnAckX86Machine

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {a : Invocation os}

abbrev RecoveryTrace := Quic.OnAck.X86_64.Trace

def recoveryChildren (z : Recovery a) : Children Cpu where
  Log := RecoveryTrace
  run k s t := k = .recovery ∧ ∃ f : Framed a s,
    let env := z.grant s f
    OnAck.Registered.First Quic.OnAck.X86_64.engine os.profile z.b
      (Quic.OnAck.X86_64.children (z.invokeAt s) env.gone env.detect) s t
  witness k s t log := k = .recovery ∧ ∃ f : Framed a s,
    let env := z.grant s f
    OnAck.Registered.Route Quic.OnAck.X86_64.engine os.profile z.b
      (Quic.OnAck.X86_64.children (z.invokeAt s) env.gone env.detect) log s t

abbrev children (z : Recovery a) := (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a (recoveryChildren z)))))

def recoveryEvent (z : Recovery a) (es : RecoveryTrace) : Observation (children z).Log :=
  .nested .recovery (.inr (.inr (.inr (.inr es))))

variable {s t : Cpu}

end Quic.FrameAck.X86_64
