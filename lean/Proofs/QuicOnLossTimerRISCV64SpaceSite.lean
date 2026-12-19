import Proofs.QuicOnLossTimerRISCV64SpaceStart
import Proofs.QuicOnLossTimerWindow
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

theorem SpaceStart.image (h : SpaceStart a k x s) (e : Loaded load a) :
    readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
  intro i hi
  let v := a.b.entry + BitVec.ofNat 64 i
  have area : (a.b.code .linuxRV).Contains v := region_hit e.geometry.code hi
  have fixed := h.framed.1.ram _ (e.protectedCode _ (.inl area))
  rw [← e.wrapper i hi]
  change mappedRead a.physical s v = mappedRead a.physical a.initial v
  unfold mappedRead
  rw [fixed]

theorem SpaceStart.linked (h : SpaceStart a k x s) (e : Loaded load a) :
    Space.Registered.LinkedCall .linuxRV (a.calls k.index)
      (mappedRead a.physical s)
      (fun v n => ∀ i < n, (mapping a s).executable (v + BitVec.ofNat 64 i))
      (a.b.pnOutput .linuxRV) := by
  apply e.bound.space_linked e.geometry k (h.image e)
  exact fun _ _ => trivial

end Quic.OnLossTimer.RISCV64
