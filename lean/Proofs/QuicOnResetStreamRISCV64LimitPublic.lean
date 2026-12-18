import Proofs.QuicOnResetStreamRISCV64LimitSetup
import Proofs.QuicOnResetStreamLimitScopes


noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def limitGuest (a : Invocation) (s : RAMMachine) : Quic.RxLimits.RISCV64.Guest :=
  ⟨s,mapping a s,a.physical,a.footprint,limitBuffers a.input,a.b.childSP .linuxRV⟩

variable {m : Bytes}

theorem limitPublic (e : Loaded load a) (k : Limiting a m s)
    (nz : (resolved a.input).offset ≠ 0)
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (resolved a.input).arena) :
    Quic.RxLimits.RISCV64.publicKey a.calls.limits (limitGuest a s) =
      limitKey a.input .linuxRV := by
  have agree := (k.view.agree e.geometry).trans same
  obtain ⟨state,req⟩ := limitRead a.input e.geometry nz (fun v => mappedBytes (mapping a s) v 8)
    (fun _ fit => mappedWord (a := a) (s := s) fit rfl) (Framed.requestSame e k.frame) agree
  unfold Quic.RxLimits.RISCV64.publicKey
  dsimp only [limitGuest]
  rw [← e.located.limits,limitReturn e.located e.link e.incoming.1,state,req]
  rfl

end Quic.OnResetStream.RISCV64
