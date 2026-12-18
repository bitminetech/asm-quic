import Proofs.QuicDerTimeRISCV64Advance
import Proofs.QuicDerTimeStore

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


theorem copyByte (e : Loaded load a) (src dst : Address)
    (ok : canWrite a.b dst 1) (room : dst.toNat + 1 ≤ 2^64) :
    bytes a (patch s (a.physical dst) 1 (mappedRead a.physical s src)) =
      transfer (bytes a s) src dst 1 := by
  have w := store_bytes (s := s) e room ok (mappedRead a.physical s src)
  rw [w]
  funext j
  unfold transfer Write.apply
  dsimp only
  split
  · next hj =>
      have : j - dst.toNat = 0 := by omega
      rw [this,Nat.add_zero,toLE_shift 1 8 _ 0 (by decide)]
      simp [bytes,mappedBytesView,mappedRead,src.isLt]
  · rfl

end Quic.DerTime.RISCV64
