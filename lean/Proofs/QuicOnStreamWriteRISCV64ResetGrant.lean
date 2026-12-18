import Proofs.QuicOnStreamWriteRISCV64EnterReset
import Proofs.QuicOnStreamWriteResetInput
import Proofs.QuicStreamResetLocalGeometry
import Proofs.QuicStreamDropChild

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.StreamFree.Registered (subinside)

abbrev ResetInput (a : Invocation) (s : RAMMachine) :=
  StreamResetLocal.Registered.Input (bytes a s) (a.b.resetBuffers .linuxRV)

def resetCall (a : Invocation) (s : RAMMachine) (i : ResetInput a s) : Quic.StreamResetLocal.RISCV64.Invocation :=
  ⟨s,a.calls.reset,a.calls.drop,a.calls.release,a.b.resetBuffers .linuxRV,
    a.physical,a.footprint,i⟩

theorem reset_writes (e : Loaded load a) :
    Within ((a.b.resetBuffers .linuxRV).stackWrite) (a.b.scratch .linuxRV) := by
  have h : Within ((a.b.resetBuffers .linuxRV).stackWrite) ((a.b.resetBuffers .linuxRV).stackRead .linuxRV) :=
    ⟨Nat.le_refl _,Nat.add_le_add_left (Nat.le_add_right _ _) _⟩
  exact subinside e.geometry.resetFrames.reset h

theorem reset_read (e : Loaded load a) {v n}
    (h : Quic.StreamResetLocal.RISCV64.canRead (a.b.resetBuffers .linuxRV) v n) : canRead a.b v n := by
  refine ⟨.inr h.1,h.2.1,.inr ?_⟩
  rcases h.2.2 with hit|ptr|err|stk
  · exact .inl hit
  · exact .inr (Geometry.inStack (subinside e.geometry.locator.1 ptr))
  · exact .inr (Geometry.inStack (subinside e.geometry.error.1 err))
  · exact .inr (Geometry.inStack (subinside e.geometry.resetFrames.reset stk))

theorem reset_write (e : Loaded load a) {v n}
    (h : Quic.StreamResetLocal.RISCV64.canWrite (a.b.resetBuffers .linuxRV) v n) : canWrite a.b v n :=
  ⟨.inr h.1,h.2.1,h.2.2.imp id (subinside (reset_writes e))⟩

theorem drop_writes (e : Loaded load a) :
    Within (((a.b.resetBuffers .linuxRV).drop .linuxRV).stackWrite .linuxRV) (a.b.scratch .linuxRV) := by
  have h : Within (((a.b.resetBuffers .linuxRV).drop .linuxRV).stackWrite .linuxRV) (((a.b.resetBuffers .linuxRV).drop .linuxRV).stackRead .linuxRV) :=
    ⟨Nat.le_refl _,Nat.add_le_add_left (Nat.le_add_right _ _) _⟩
  exact subinside e.geometry.resetFrames.drop h

theorem drop_read (e : Loaded load a) {v n}
    (h : Quic.StreamDrop.RISCV64.canRead ((a.b.resetBuffers .linuxRV).drop .linuxRV) v n) : canRead a.b v n := by
  refine ⟨.inr h.1,h.2.1,.inr ?_⟩
  rcases h.2.2 with hit|ptr|stk
  · exact .inl hit
  · exact .inr (Geometry.inStack (subinside e.geometry.locator.1 ptr))
  · exact .inr (Geometry.inStack (subinside e.geometry.resetFrames.drop stk))

theorem drop_write (e : Loaded load a) {v n}
    (h : Quic.StreamDrop.RISCV64.canWrite ((a.b.resetBuffers .linuxRV).drop .linuxRV) v n) : canWrite a.b v n :=
  ⟨.inr h.1,h.2.1,h.2.2.imp id (subinside (drop_writes e))⟩

theorem receive_writes (e : Loaded load a) :
    Within (((a.b.resetBuffers .linuxRV).receiver .linuxRV).stackWrite .linuxRV) (a.b.scratch .linuxRV) := by
  have h : Within (((a.b.resetBuffers .linuxRV).receiver .linuxRV).stackWrite .linuxRV) (((a.b.resetBuffers .linuxRV).receiver .linuxRV).stackRead .linuxRV) :=
    ⟨Nat.le_refl _,Nat.add_le_add_left (Nat.le_add_right _ _) _⟩
  exact subinside e.geometry.resetFrames.receive h

theorem receive_read (e : Loaded load a) {v n}
    (h : Quic.StreamDropRx.RISCV64.canRead ((a.b.resetBuffers .linuxRV).receiver .linuxRV) v n) : canRead a.b v n := by
  refine ⟨.inr h.1,h.2.1,.inr ?_⟩
  rcases h.2.2 with hit|ptr|stk
  · exact .inl hit
  · exact .inr (Geometry.inStack (subinside e.geometry.resetFrames.word ptr))
  · exact .inr (Geometry.inStack (subinside e.geometry.resetFrames.receive stk))

theorem receive_write (e : Loaded load a) {v n}
    (h : Quic.StreamDropRx.RISCV64.canWrite ((a.b.resetBuffers .linuxRV).receiver .linuxRV) v n) : canWrite a.b v n :=
  ⟨.inr h.1,h.2.1,h.2.2.imp id (subinside (receive_writes e))⟩


end Quic.OnStreamWrite.RISCV64
