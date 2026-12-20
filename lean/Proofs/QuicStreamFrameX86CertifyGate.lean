import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86GateReady

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

open MayElicit.Contract

theorem grantedGate (e : Loaded l a) (z : GateImage a ring) (h : LiveGate a s) :
    gateGranted os a ring s := by
  have bind := gateBound e z
  have auth := gatePermissions e z
  have key := h.gate_key ring
  cases os
  case linux =>
    exact bind.admission e.geometry e.incoming.1 e.located e.link
      (MayElicit.X86Frame.machine .linux) ⟨ring,a.b.child .admission,gateGrants a,s⟩
      (readyGate e z h .linux ring rfl rfl) rfl key ⟨auth.fetch,auth.read,auth.write⟩
  case macos =>
    exact bind.admission e.geometry e.incoming.1 e.located e.link
      (MayElicit.X86Frame.machine .macos) ⟨ring,a.b.child .admission,gateGrants a,s⟩
      (readyGate e z h .macos ring rfl rfl) rfl key ⟨auth.fetch,auth.read,auth.write⟩
  case windows =>
    exact bind.admission e.geometry e.incoming.1 e.located e.link
      (MayElicit.X86Frame.machine .windows) ⟨ring,a.b.child .admission,gateGrants a,s⟩
      (readyGate e z h .windows ring rfl rfl) rfl key ⟨auth.fetch,auth.read,auth.write⟩

def gateTrace (p : Profile) (b : Buffers) (ring : Load p) :=
  planned p (gateKey p b ring)

theorem throughGate (e : Loaded l a) (z : GateImage a ring) (rest : Children Cpu) :
    ∃ t, Route engine os.profile a.b (gateChildren a ring rest)
      (((entering os.profile a).map Observation.step) ++
        [.nested .admission (.inl (gateTrace os.profile a.b ring))]) a.initial t ∧
      (∃ s, LiveGate a s ∧ GatePost a s t) ∧
      (gateTrace os.profile a.b ring).length = MayElicit.Resources.steps os.profile := by
  obtain ⟨s,head,h⟩ := launchGate e (gateChildren a ring rest) (gateCanonical e z).1
  obtain ⟨t,path,post,len⟩ := runGate e h (grantedGate e z h) rest
  exact ⟨t,.append head path,⟨s,h,post⟩,len⟩

end Quic.StreamFrame.X86_64
