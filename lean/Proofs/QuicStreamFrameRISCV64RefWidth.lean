import Proofs.QuicStreamFrameMixed
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64RefMemory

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

theorem readFour (a : Invocation) (s : RAMMachine) (v : Address) (fit : v.toNat+4 ≤ 2^64) :
    mappedBytes (mapping a s) v 4 = (wordAt (bytes a s) v).setWidth 32 := by
  rw [lowFour,← mapped_readLE _ _ _ _ fit,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem storedPatch (e : Loaded l a) {v : Address} {n : Nat} (u : RAMMachine)
    (fit : v.toNat+n ≤ 2^64) (scope : canWrite a.b v n) (value : BitVec (8*n)) :
    Stored (bytes a u) (bytes a (patch u (a.physical v) n value)) v n value.toNat := by
  apply Stored.ofWrite (store_bytes e fit scope value)
  rw [show 256 = 2^8 by rfl,← Nat.pow_mul]
  exact value.isLt

end Quic.StreamFrame.RISCV64
