import Expected.QuicOnResetStreamRISCV64Children


noncomputable section
namespace Quic.OnResetStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnResetStream.Registered


open Quic.RISCV64.WordRAM

/-- The callee protects only the translation footprint and non-scratch registers.
    The platform grants below apply to exactly those states, including states
    where ordinary writable data has changed. -/
structure LimitLease (a : Invocation) : Prop where
  fetch : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame a.footprint s t →
    ∀ j ∈ Quic.RxLimits.RISCV64.sites,
      InitialFetchGranules (mapping a s) t (RxLimits.address a.b.limitsEntry j)
        (Quic.RxLimits.RISCV64.halfword j) (Quic.RxLimits.RISCV64.halfword (j + 2))
  read : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame a.footprint s t →
    ∀ v, canRead a.b v 8 → (∀ i < 8, t.mem[(a.physical (RxLimits.address v i)).toNat]? =
      s.mem[(a.physical (RxLimits.address v i)).toNat]?) →
      Quic.RxLimits.RISCV64.ReadGrant (mapping a s) t v
  write : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame a.footprint s t →
    ∀ v, canWrite a.b v 8 → OrdinaryWordWrite t v (a.physical v)

end Quic.OnResetStream.RISCV64
