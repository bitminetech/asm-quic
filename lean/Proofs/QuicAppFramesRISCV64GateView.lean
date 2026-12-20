import Expected.QuicAppFramesRISCV64GateCall
import Proofs.QuicAppFramesGateInput
import Proofs.QuicAppFramesRISCV64GateLaunch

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

theorem LiveGate.gate_ra (h : LiveGate a s ctx) : (gateArgs a s).ra = resume a.b (gateCall ctx.c) := by
  simp [gateArgs,h.returning]

theorem LiveGate.gate_key (h : LiveGate a s ctx) (ring : Load .linuxRV)
    (fixed : a.b.child .admission = (MayElicit.coordinates .linuxRV).gate)
    (linked : ring.actualEntry = (MayElicit.coordinates .linuxRV).ring) :
    MayElicit.RVImage.gateKey (gateArgs a s) =
      gateKey .linuxRV a.b ring ctx.c := by
  apply sameKey
  · intro i
    cases i
    · exact fixed.symm
    · exact linked.symm
    · exact rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · rw [show (MayElicit.RVImage.gateKey (gateArgs a s)).continuation = _ from h.gate_ra]
    cases ctx.c <;> rfl

theorem LiveGate.gate_input (e : Loaded l a) (h : LiveGate a s ctx) :
    MayElicit.RVImage.entryInput (gateArgs a s) = {ctx.gate with needsReference := ctx.c.need} := by
  have fields : gateInput .linuxRV a.b (fun v => mappedBytes (mapping a s) v 8) =
      {ctx.gate with needsReference := ctx.c.need} := by
    apply h.bank.gateInput_eq e.geometry h.values
    · exact fun _ valid => mappedWord valid rfl
    · exact .head _
    · intro; contradiction
  exact fields

end Quic.AppFrames.RISCV64
