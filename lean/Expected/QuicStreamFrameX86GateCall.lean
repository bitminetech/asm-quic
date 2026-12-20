import Expected.QuicStreamFrameGateCall
import Expected.QuicStreamFrameX86Platform
import Expected.QuicMayElicitX86Baseline

namespace Quic.StreamFrame.X86_64

open X86
open Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load)
open MayElicit.Contract

variable {os : OS}

def gateGrants (a : Invocation os) : MayElicit.X86Frame.Grants :=
  ⟨a.readable,a.writable,a.executable⟩

def gateRun : (os : OS) → Invocation os → Load os.profile → Cpu → Observations → Cpu → Prop
  | .linux,a,ring,s =>
    MayElicit.X86Frame.run (os := .linux) ⟨ring,a.b.child .admission,gateGrants a,s⟩
  | .macos,a,ring,s =>
    MayElicit.X86Frame.run (os := .macos) ⟨ring,a.b.child .admission,gateGrants a,s⟩
  | .windows,a,ring,s =>
    MayElicit.X86Frame.run (os := .windows) ⟨ring,a.b.child .admission,gateGrants a,s⟩

def gateGranted : (os : OS) → Invocation os → Load os.profile → Cpu → Prop
  | .linux,a,ring,s =>
    (MayElicit.X86Frame.machine .linux).Admitted ⟨ring,a.b.child .admission,gateGrants a,s⟩
  | .macos,a,ring,s =>
    (MayElicit.X86Frame.machine .macos).Admitted ⟨ring,a.b.child .admission,gateGrants a,s⟩
  | .windows,a,ring,s =>
    (MayElicit.X86Frame.machine .windows).Admitted ⟨ring,a.b.child .admission,gateGrants a,s⟩

def gateChildren (a : Invocation os) (ring : Load os.profile) (rest : Children Cpu) :=
  withGate rest (gateRun os a ring) (gateGranted os a ring)

end Quic.StreamFrame.X86_64
