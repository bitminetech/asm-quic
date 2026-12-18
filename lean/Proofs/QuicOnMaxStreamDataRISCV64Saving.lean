import Proofs.QuicOnMaxStreamDataRISCV64Transfer
import Proofs.QuicOnMaxStreamDataSaving

noncomputable section
namespace Quic.OnMaxStreamData.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnMaxStreamData.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def original (a : Invocation) := bytes a a.initial

abbrev SavingAt (a : Invocation) (lo hi : Nat) (s : RAMMachine) :=
  Saving (buffers a) (original a) (saveBase (buffers a)) (saved a) lo hi (bytes a s)

theorem save_position (a : Invocation) (j : Nat) :
    saveBase (buffers a) + BitVec.ofNat 64 (8*j) =
      (buffers a).fp .linuxRV + BitVec.ofNat 64 (0+8*j) := by
  unfold saveBase
  rw [frame_eq _, BitVec.ofNat_add, ← BitVec.add_assoc]
  simp

theorem save_cell (e : Loaded load a) (j : Nat) (hi : j < (saved a).length) :
    Cell .linuxRV (buffers a) (saveBase (buffers a) + BitVec.ofNat 64 (8*j)) := by
  change j < 10 at hi
  exact e.geometry.cell (save_position a j)
    (by simp only [Registered.frame] <;> omega) (by omega)

theorem save_address (e : Loaded load a) (j : Nat) (hi : j < (saved a).length) :
    (saveBase (buffers a) + BitVec.ofNat 64 (8*j)).toNat =
      (saveBase (buffers a)).toNat + 8*j := by
  have c := save_cell e j hi
  have := e.geometry.fp_nat
  have lo := e.geometry.below
  change j < 10 at hi
  unfold saveBase
  rw [frame_eq _]
  have frameSize : Registered.frame .linuxRV = 112 := rfl
  unfold writable at lo
  simp only [buffers, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end Quic.OnMaxStreamData.RISCV64
