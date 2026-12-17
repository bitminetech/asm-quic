import Proofs.QuicStreamFreeRISCV64Exit
import Proofs.QuicStreamFreeWindow
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem lookup_code (e : Loaded load a) (f : Framed a s) :
    LookupCode .linuxRV (buffers a) load a.calls (mapping a s).byteAt
      (fun v n => ∀ i, i < n → (mapping a s).executable (v + BitVec.ofNat 64 i))
      (frameBase (buffers a)) (inputCell (buffers a)) (outputCell (buffers a)) := by
  refine ⟨e.geometry,e.link,e.incoming.1,congrArg (·.actualEntry) e.caller,
    wrapper_bytes e f.1,?_,by rfl,by rfl,(outputCell_fit e).read⟩
  exact fun _ _ _ _ _ => trivial

theorem cells_apart (e : Loaded load a) :
    (Region.mk (outputCell (buffers a)) 8).Disjoint ⟨inputCell (buffers a),8⟩ := by
  have valid := (outputCell_fit e).fit
  have lo := e.geometry.stackNonWrapping
  rw [(sizes (buffers a)).stack] at lo
  intro v x y
  unfold Region.Contains at x y
  dsimp only at x y
  have high : (inputCell (buffers a)).toNat + 8 = (outputCell (buffers a)).toNat := by
    unfold inputCell outputCell frameBase
    bv_omega
  omega

end Quic.StreamFree.RISCV64
