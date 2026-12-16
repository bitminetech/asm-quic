import Proofs.QuicRecordGoneRISCV64Choose
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


theorem loss_byte (e : Loaded l a) {i : Nat}
    (mode : (req a).acknowledged = false) (res : Resident a.input) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s)) :
    (mappedBytes (mapping a s) (recordPtr a + 18) 1).setWidth 64 = pn a := by
  have b : mappedBytes (mapping a s) (recordPtr a + 18) 1 =
      (arena a s ((req a).record+18)).toBitVec := (record_byte (s := s) e 18 (by decide)).2
  have val : (arena a s ((req a).record+18)).toNat = (pn a).toNat :=
    (loss_space a.input res mode prev).trans (index_eq _ _).symm
  rw [b]
  generalize arena a s ((req a).record+18) = x at *
  change x.toBitVec.setWidth 64 = _
  rw [show pn a = BitVec.ofNat 64 x.toBitVec.toNat from by
    change _ = BitVec.ofNat 64 x.toNat
    rw [val,BitVec.ofNat_toNat];rfl,BitVec.ofNat_toNat]

end Quic.RecordGone.RISCV64