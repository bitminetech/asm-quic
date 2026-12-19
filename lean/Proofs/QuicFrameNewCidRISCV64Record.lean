import Proofs.QuicFrameNewCidRecord
import Proofs.QuicFrameNewCidRISCV64Unpack

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


theorem args_eq (b : Buffers) :
    b.staged .linuxRV = frameBase b + 80 := by rfl

theorem spill_keep (e : Loaded load a) {d : Nat} {mem : Bytes}
    (spilled : Spill (saveBase (buffers a)) (saved a) mem)
    (ok : d + 8 ≤ 48) (w : Address) :
    Spill (saveBase (buffers a)) (saved a)
      (written mem (a.b.staged .linuxRV + BitVec.ofNat 64 d) w) := by
  apply spilled.keep
  intro i hi
  apply wordPreserved
  rw [e.geometry.args_pos _ ok,e.geometry.args_absolute,save_position]
  have g := e.geometry
  have bound : i < 10 := hi
  have size : frame .linuxRV = 128 := by rfl
  rw [Quic.HeapAlloc.Registered.offset_nat (w := 8) g.frameValid (by change _ ≤ frame .linuxRV; rw [size]; omega) (by decide)]
  have pos : argOffset .linuxRV = 80 := by rfl
  rw [pos]
  simp only [buffers]
  omega

theorem Initialized.store {base addr : Address} {off : Nat} {v : BitVec (8*8)}
    (h : Initialized s) : Initialized (storeStep base off s addr 8 v) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl; contradiction
  have np : j ≠ .nextPC := by rintro rfl; contradiction
  unfold storeStep stage
  rw [read_put_other _ _ _ _ pc,patch_regs,read_put_other _ _ _ _ np]
  exact h j hj

end Quic.FrameNewCid.RISCV64
