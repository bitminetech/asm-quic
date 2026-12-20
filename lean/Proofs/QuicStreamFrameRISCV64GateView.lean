import Proofs.QuicStreamFrameGateInput
import Expected.QuicMayElicitRVBaseline
import Proofs.QuicStreamFrameRISCV64GateLaunch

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

def gateArgs (a : Invocation) (s : RAMMachine) : MayElicit.RVImage.Args :=
  ⟨s,childSP .linuxRV a.b,a.b.entry+70,a.b.connection,a.b.packet+40,a.b.request+40,
    localPtr .linuxRV a.b 112,localPtr .linuxRV a.b 120,a.physical,mapping a s⟩

theorem gate_key (ring : Load .linuxRV)
    (fixed : a.b.child .admission = (MayElicit.coordinates .linuxRV).gate)
    (linked : ring.actualEntry = (MayElicit.coordinates .linuxRV).ring) :
    MayElicit.RVImage.gateKey (gateArgs a s) =
      gateKey .linuxRV a.b ring := by
  apply sameKey
  · intro i
    cases i
    · exact fixed.symm
    · exact linked.symm
    · exact Geometry.lowStack
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · rfl

theorem LiveGate.gate_input (e : Loaded l a) (h : LiveGate a s) :
    MayElicit.RVImage.entryInput (gateArgs a s) = {a.b.q.gate with needsReference := 1} := by
  have fields : gateInput .linuxRV a.b (fun v => mappedBytes (mapping a s) v 8) =
      {a.b.q.gate with needsReference := 1} := by
    apply h.bank.gateInput_eq e.geometry e.fields
    · exact fun _ valid => mappedWord valid rfl
    · exact fun _ valid => mappedWord valid rfl
    · exact .head _
  exact fields

end Quic.StreamFrame.RISCV64
