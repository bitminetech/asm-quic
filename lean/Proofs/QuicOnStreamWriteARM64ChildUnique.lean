import Expected.QuicOnStreamWriteARM64Children
import Proofs.QuicOnStreamWriteResetBinding
import Proofs.QuicStreamResetLocalARM64Unique
import Proofs.QuicHeapAllocARM64Fetch

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {os : OS} {a : Invocation os} {s u t : State}

theorem resetUnique (geo : Geometry os.profile a.b)
    (x : transition a .reset s u) (y : transition a .reset s t) : u = t := by
  obtain ⟨_, x, hu⟩ := x
  obtain ⟨_, y, ht⟩ := y
  exact (Quic.StreamResetLocal.ARM64.complete_unique (os := os) geo.resetGeo x y hu ht).2

theorem allocUnique (geo : Geometry os.profile a.b)
    (ret : (a.b.allocBuffers os.profile).continuation = continuation a.calls.alloc)
    (x : transition a .alloc s u) (y : transition a .alloc s t) : u = t := by
  obtain ⟨_, x, hu⟩ := x
  obtain ⟨_, y, ht⟩ := y
  refine (Quic.HeapAlloc.ARM64.first_return_unique x y (hu.trans ht.symm) ?_).2
  intro i eq
  have ok : 4 * i.val + 1 ≤ (a.b.allocCode os.profile).size := by
    have h : i.val < 58 := i.isLt
    change _ ≤ allocatorSize os.profile
    cases os <;> change _ ≤ 232 <;> omega
  have hit : (a.b.allocBuffers os.profile).continuation =
      a.b.alloc + BitVec.ofNat 64 (4 * i.val) := ret.trans (hu.symm.trans eq)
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

end Quic.OnStreamWrite.ARM64
