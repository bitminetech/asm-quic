import Proofs.QuicOnStreamWriteRISCV64CopyOut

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

def enqueueLog (a : Invocation) :=
  (initLog a.b a.x ++ payloadLog a.b ++ copyCallLog a.b).map Observation.step ++
    [.copy (copyEvents a)]

theorem enqueue (e : Loaded load a) (c : Control a (allocatedArena a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 128)) (live : Active a s)
    (value : HasWord s 10 (BitVec.ofNat 64 a.x.chunk)) (room : Space a.x) (more : 0 < a.x.count) :
    ∃ t, Route engine .linuxRV a.b (children a) (enqueueLog a) s t ∧
      (copyEvents a).length ≤ 7 * a.x.count + 9 ∧ Control a (copyArena a) t ∧
      Active a t ∧ HasWord t 19 (BitVec.ofNat 64 a.x.chunk) ∧ t.regs.get? .PC = some (address (buffers a).entry 158) := by
  obtain ⟨v,run,k⟩ := to_copy e c pc live value room
  obtain ⟨t,h⟩ := copy_exec e k room more
  have allowed := ((init_scope e room).append (payload_scope e)).append (copyCall_scope e)
  have path := copy_route k.pc h.witness
  exact ⟨t,.append (.block run allowed) path,h.bound,h.control e k room more⟩

end Quic.OnStreamWrite.RISCV64
