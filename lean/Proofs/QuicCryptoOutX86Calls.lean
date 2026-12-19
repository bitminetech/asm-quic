import Proofs.QuicTlsAppendX86_64Aligned
import Proofs.QuicCryptoOutX86AllocGrant
import Proofs.QuicHeapAllocX86
import Proofs.QuicHeapAllocX86Fetch

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CryptoOut.Registered

set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {os : OS} {a : Invocation os} {s u t : Cpu}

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

theorem coverage_checked (os : OS) : coverage os :=
  by cases os <;> first
    | exact ⟨Quic.HeapAlloc.X86_64.linux_equal,Quic.TlsAppend.X86_64.linux_aligned_equal⟩
    | exact ⟨Quic.HeapAlloc.X86_64.macos_equal,Quic.TlsAppend.X86_64.macos_aligned_equal⟩
    | exact ⟨Quic.HeapAlloc.X86_64.windows_equal,Quic.TlsAppend.X86_64.windows_aligned_equal⟩

theorem alloc_route {es} (geo : Geometry os.profile a.b)
    (ret : (a.b.allocBuffers os.profile).continuation = continuation a.calls.alloc)
    (pc : engine.pc s = some a.b.alloc) (w : allocationWitness a s t es) :
    Route engine os.profile a.b (children a) [.alloc es] s t := by
  have run : transition a .alloc s t := ⟨es, w.choose_spec.2.2.2⟩
  exact .call .alloc pc run ⟨coverage_checked os, w⟩ (fun _ => allocUnique geo ret run)

end Quic.CryptoOut.X86_64
