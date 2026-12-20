import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesX86GateImage
import Proofs.QuicAppFramesX86GateReady

namespace Quic.AppFrames.X86_64
variable {ctx : Registered.GateContext}
open X86
open Quic.Baseline Quic.AppFrames.Registered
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

theorem grantedGate (e : Loaded l a) (z : GateImage a ring) (h : LiveGate a s ctx) :
    gateGranted os a ring s := by
  have bind := gateBound e z
  have auth := gatePermissions e z
  have key := h.gate_key ring
  cases os
  case linux =>
    exact bind.admission (c := ctx.c) e.geometry e.incoming.1 e.located e.link
      (MayElicit.X86Frame.machine .linux) ⟨ring,a.b.child .admission,gateGrants a,s⟩
      (readyGate e z h .linux ring rfl rfl) rfl key ⟨auth.fetch,auth.read,auth.write⟩
  case macos =>
    exact bind.admission (c := ctx.c) e.geometry e.incoming.1 e.located e.link
      (MayElicit.X86Frame.machine .macos) ⟨ring,a.b.child .admission,gateGrants a,s⟩
      (readyGate e z h .macos ring rfl rfl) rfl key ⟨auth.fetch,auth.read,auth.write⟩
  case windows =>
    exact bind.admission (c := ctx.c) e.geometry e.incoming.1 e.located e.link
      (MayElicit.X86Frame.machine .windows) ⟨ring,a.b.child .admission,gateGrants a,s⟩
      (readyGate e z h .windows ring rfl rfl) rfl key ⟨auth.fetch,auth.read,auth.write⟩

end Quic.AppFrames.X86_64
