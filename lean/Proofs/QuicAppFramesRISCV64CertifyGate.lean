import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64GateReady

noncomputable section
namespace Quic.AppFrames.RISCV64
variable {ctx : Registered.GateContext}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

open MayElicit.Contract

theorem grantedGate (e : Loaded l a) (z : GateImage a ring) (h : LiveGate a s ctx) :
    gateGranted a ring s := by
  have bind := gateBound e z
  have auth := gatePermissions (s := s) e z
  obtain ⟨fixed,target,_⟩ := gateFixed e z
  exact bind.admission (c := ctx.c) e.geometry e.incoming.1 e.located e.link
    MayElicit.RVImage.machine (gateInvocation a ring s) ⟨readyGate e z h,(gateRAM h z).separate⟩
    rfl (h.gate_key ring fixed target) auth

end Quic.AppFrames.RISCV64
