import Expected.QuicStreamFrameGateCall
import Expected.QuicStreamFrameARM64Platform
import Expected.QuicMayElicitARM64Baseline

namespace Quic.StreamFrame.ARM64

open Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load)
open MayElicit.Contract

variable {os : OS}

def gateRun : (os : OS) → Invocation os → Load os.profile → Arm64.State → Observations → Arm64.State → Prop
  | .linux,a,ring,s =>
    MayElicit.ARM64Frame.run (os := .linux) ⟨ring,a.b.child .admission,s⟩
  | .macos,a,ring,s =>
    MayElicit.ARM64Frame.run (os := .macos) ⟨ring,a.b.child .admission,s⟩
  | .windows,a,ring,s =>
    MayElicit.ARM64Frame.run (os := .windows) ⟨ring,a.b.child .admission,s⟩

def gateGranted : (os : OS) → Invocation os → Load os.profile → Arm64.State → Prop
  | .linux,a,ring,s =>
    (MayElicit.ARM64Frame.machine .linux).Admitted ⟨ring,a.b.child .admission,s⟩
  | .macos,a,ring,s =>
    (MayElicit.ARM64Frame.machine .macos).Admitted ⟨ring,a.b.child .admission,s⟩
  | .windows,a,ring,s =>
    (MayElicit.ARM64Frame.machine .windows).Admitted ⟨ring,a.b.child .admission,s⟩

def gateChildren (a : Invocation os) (ring : Load os.profile) (rest : Children Arm64.State) :=
  withGate rest (gateRun os a ring) (gateGranted os a ring)

end Quic.StreamFrame.ARM64
