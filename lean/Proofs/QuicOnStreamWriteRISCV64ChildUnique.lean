import Expected.QuicOnStreamWriteRISCV64Children
import Proofs.QuicOnStreamWriteResetBinding
import Proofs.QuicStreamResetLocalRISCV64Unique
import Proofs.QuicHeapAllocRISCV64Fetch

noncomputable section
namespace Quic.OnStreamWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {a : Invocation} {s u t : RAMMachine}

theorem resetUnique (geo : Geometry .linuxRV a.b)
    (x : transition a .reset s u) (y : transition a .reset s t) : u = t := by
  obtain ⟨_, x, hu⟩ := x
  obtain ⟨_, y, ht⟩ := y
  exact (Quic.StreamResetLocal.RISCV64.complete_unique geo.resetGeo x y hu ht).2

theorem allocUnique (geo : Geometry .linuxRV a.b)
    (ret : (a.b.allocBuffers .linuxRV).continuation = continuation a.calls.alloc)
    (x : transition a .alloc s u) (y : transition a .alloc s t) : u = t := by
  obtain ⟨_, x, hu⟩ := x
  obtain ⟨_, y, ht⟩ := y
  refine (Quic.HeapAlloc.RISCV64.first_return_unique x y (hu.trans ht.symm) ?_).2
  intro i site eq
  have tested : ∀ j ∈ Quic.HeapAlloc.RISCV64.sites, j + 1 ≤ 232 := by decide +kernel
  have ok : i + 1 ≤ (a.b.allocCode .linuxRV).size := by
    exact tested i site
  have hit : (a.b.allocBuffers .linuxRV).continuation =
      a.b.alloc + BitVec.ofNat 64 i := ret.trans (Option.some.inj (hu.symm.trans eq))
  apply geo.allocGeo.returnOutside
  have addr := HeapAlloc.Registered.offset_nat (geo.executable
    (r := a.b.allocCode .linuxRV) (by simp [Buffers.images])) ok (by decide)
  change (a.b.allocCode .linuxRV).Contains (a.b.allocBuffers .linuxRV).continuation
  unfold Region.Contains
  rw [hit]
  change (a.b.allocCode .linuxRV).base.toNat ≤ ((a.b.allocCode .linuxRV).base + _).toNat ∧
    ((a.b.allocCode .linuxRV).base + _).toNat < _
  rw [addr]
  omega

end Quic.OnStreamWrite.RISCV64
