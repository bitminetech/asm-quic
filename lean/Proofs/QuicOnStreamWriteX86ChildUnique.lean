import Expected.QuicOnStreamWriteX86Children
import Proofs.QuicOnStreamWriteResetBinding
import Proofs.QuicStreamResetLocalX86Unique
import Proofs.QuicHeapAllocX86Fetch

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {os : OS} {a : Invocation os} {s u t : Cpu}

theorem resetUnique (geo : Geometry os.profile a.b)
    (x : transition a .reset s u) (y : transition a .reset s t) : u = t := by
  obtain ⟨_, x, hu⟩ := x
  obtain ⟨_, y, ht⟩ := y
  exact (Quic.StreamResetLocal.X86_64.complete_unique (os := os) geo.resetGeo x y hu ht).2

theorem allocUnique (geo : Geometry os.profile a.b)
    (ret : (a.b.allocBuffers os.profile).continuation = continuation a.calls.alloc)
    (x : transition a .alloc s u) (y : transition a .alloc s t) : u = t := by
  obtain ⟨_, x, hu⟩ := x
  obtain ⟨_, y, ht⟩ := y
  refine (Quic.HeapAlloc.X86_64.first_return_unique x y (hu.trans ht.symm) ?_).2
  intro i site eq
  have tested : ∀ j ∈ Quic.HeapAlloc.X86_64.sites, j + 1 ≤ 226 := by decide +kernel
  have ok : i + 1 ≤ (a.b.allocCode os.profile).size := by
    cases os <;> exact tested i site
  have hit : (a.b.allocBuffers os.profile).continuation =
      a.b.alloc + BitVec.ofNat 64 i := ret.trans (hu.symm.trans eq)
  apply geo.allocGeo.returnOutside
  have addr := HeapAlloc.Registered.offset_nat (geo.executable
    (r := a.b.allocCode os.profile) (by simp [Buffers.images])) ok (by decide)
  change (a.b.allocCode os.profile).Contains (a.b.allocBuffers os.profile).continuation
  unfold Region.Contains
  rw [hit]
  change (a.b.allocCode os.profile).base.toNat ≤ ((a.b.allocCode os.profile).base + _).toNat ∧
    ((a.b.allocCode os.profile).base + _).toNat < _
  rw [addr]
  omega

end Quic.OnStreamWrite.X86_64
