import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64GateReady

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

theorem grantedGate (e : Loaded l a) (z : GateImage a ring) (h : LiveGate a s) :
    gateGranted a ring s := by
  have bind := gateBound e z
  have auth := gatePermissions (s := s) e z
  obtain ⟨fixed,target,_⟩ := gateFixed e z
  exact bind.admission e.geometry e.incoming.1 e.located e.link
    MayElicit.RVImage.machine (gateCall a ring s) ⟨readyGate e z h,(gateRAM h z).separate⟩
    rfl (gate_key (s := s) ring fixed target) auth

def gateTrace (b : Buffers) (ring : Load .linuxRV) :=
  planned .linuxRV (gateKey .linuxRV b ring)

theorem throughGate (e : Loaded l a) (z : GateImage a ring) (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (gateChildren a ring rest)
      (((entering a).map Observation.step) ++
        [.nested .admission (.inl (gateTrace a.b ring))]) a.initial t ∧
      (∃ s, LiveGate a s ∧ GatePost a s t) ∧
      (gateTrace a.b ring).length = MayElicit.Resources.steps .linuxRV := by
  have dest : (a.b.child .admission).toNat % 4 = 0 := by
    rw [(gateFixed e z).1]; decide
  obtain ⟨s,head,h⟩ := launchGate e (gateChildren a ring rest) dest
  obtain ⟨t,path,post,len⟩ := runGate e h (grantedGate e z h) rest
  exact ⟨t,.append head path,⟨s,h,post⟩,len⟩

end Quic.StreamFrame.RISCV64
