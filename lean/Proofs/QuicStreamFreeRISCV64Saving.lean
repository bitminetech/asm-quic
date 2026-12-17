import Proofs.QuicStreamFreeRISCV64Return
import Proofs.QuicStreamFreeProgress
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

def original (a : Invocation) := stateBytes (bytes a a.initial) (buffers a)

abbrev SavingAt (a : Invocation) (lo hi : Nat) (s : RAMMachine) :=
  Saving (buffers a) (original a) (saveBase (buffers a)) (saved a) lo hi (bytes a s)

theorem save_address (e : Loaded load a) (j : Nat) (hi : j < (saved a).length) :
    (saveBase (buffers a) + BitVec.ofNat 64 (8*j)).toNat =
      (saveBase (buffers a)).toNat + 8*j := by
  have lo := e.geometry.stackNonWrapping
  rw [(sizes (buffers a)).stack] at lo
  change j < 13 at hi
  unfold saveBase frameBase
  simp [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem save_cell (e : Loaded load a) (j : Nat) (hi : j < (saved a).length) :
    Cell .linuxRV (buffers a) (saveBase (buffers a) + BitVec.ofNat 64 (8*j)) := by
  change j < 13 at hi
  have eq : saveBase (buffers a) + BitVec.ofNat 64 (8*j) =
      (buffers a).stackBase .linuxRV + BitVec.ofNat 64 (0+8*j) := by
    unfold saveBase frameBase Buffers.stackBase
    rw [(sizes (buffers a)).stack,BitVec.ofNat_add]
    bv_omega
  rw [eq]
  exact frame_cell e (by omega) (by omega)

theorem offset_input (e : Loaded load a) (f : Framed a s) :
    mappedBytes (mapping a s) (buffers a).offset 8 = BitVec.ofNat 64 a.input.layout.stream := by
  have fit : (buffers a).offset.toNat + 8 ≤ 2^64 := e.geometry.offsetValid
  rw [mappedWord fit (show bytes a s = bytes a s from rfl)]
  exact e.geometry.offset_input a.input f.2

end Quic.StreamFree.RISCV64
