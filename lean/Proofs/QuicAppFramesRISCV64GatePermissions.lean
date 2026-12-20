import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64GateRun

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

theorem gatePermissions (e : Loaded l a) (z : GateImage a ring) :
    GatePermissions .linuxRV a.b ring (MayElicit.RVImage.machine.grant (gateInvocation a ring s)) := by
  refine ⟨?_,?_,?_⟩
  · intro k mem v live
    exact z.fetch k mem v live
  · intro v live
    exact e.readable v live
  · intro v live
    exact live

theorem gateBound (e : Loaded l a) (z : GateImage a ring) :
    GateLoad l ring a.b := e.caller ▸ z.binding

theorem gateFixed (e : Loaded l a) (z : GateImage a ring) :
    a.b.child .admission = (MayElicit.coordinates .linuxRV).gate ∧
    ring.actualEntry = MayElicit.RVCall.target ∧ ring.actualCall = MayElicit.RVCall.pc := by
  have bind := gateBound e z
  have pos := bind.position e.incoming.1 e.located e.link
  have fixed : a.b.child .admission = (MayElicit.coordinates .linuxRV).gate := by
    rw [pos.1,z.fixed];decide
  exact ⟨fixed,by rw [ring.entryIdentity,bind.target,z.fixed];decide,
    by rw [pos.2,fixed];decide⟩

theorem gateRAM (h : LiveGate a s ctx) (z : GateImage a ring) : GateRAM (gateArgs a s) := by
  apply z.ram _ h.frame.platform
  intro v outside
  have eq := (h.bank.outside v outside.2.2.2.2).trans (h.outside v outside)
  unfold bytes mappedBytesView at eq
  rw [if_pos v.isLt,if_pos v.isLt] at eq
  simpa using congrArg UInt8.toBitVec eq

end Quic.AppFrames.RISCV64
