import Proofs.QuicRefAckedRISCV64Tag
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



theorem compare2 (v : UInt8) :
    Quic.HeapFree.RISCV64.Condition.holds .eq (v.toBitVec.setWidth 64) 2 =
      decide (v = 2) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare7 (v : UInt8) :
    Quic.HeapFree.RISCV64.Condition.holds .ne (v.toBitVec.setWidth 64) 7 =
      decide (v ≠ 7) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

end Quic.RefAcked.RISCV64
