import Expected.QuicOnLossTimerRISCV64Platform
import Expected.QuicCryptoUnackedRISCV64Baseline
noncomputable section

namespace Quic.OnLossTimer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered

open Quic.RISCV64.WordRAM

def unackedCode (b : Buffers) : Region := ⟨b.child .unacked,CryptoUnacked.rvImage.length⟩

structure UnackedEnv (a : Invocation) where
  valid : (unackedCode a.b).Valid
  state : a.b.arena.Disjoint (unackedCode a.b)
  stack : (a.b.stack .linuxRV).Disjoint (unackedCode a.b)
  separate : (a.b.code .linuxRV).Disjoint (unackedCode a.b)
  aligned : (a.b.child .unacked).toNat % 4 = 0
  footprint : Nat → Prop
  reserve : ∀ i < 8, ¬ footprint (a.physical (a.b.work .linuxRV + 16 + BitVec.ofNat 64 i)).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint s t →
    ∀ i ∈ CryptoUnacked.RISCV64.sites,
      InitialFetchGranules (mapping a t) t (a.b.child .unacked + BitVec.ofNat 64 i)
        (CryptoUnacked.RISCV64.halfword i) (CryptoUnacked.RISCV64.halfword (i + 2))
  read : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint s t →
    ∀ v n, (n = 1 ∨ n = 8) → (inside a.b.arena v n ∨ inside ⟨a.b.work .linuxRV,16⟩ v n) →
      (transform_effective_address (.Virtaddr v) (.Load .Data)).run t = .ok (.Virtaddr v) t ∧
      OrdinaryRead (mapping a t) t v n (.Load .Data)
  write : ∀ s, PlatformFrame a s → ∀ t, ProtectedFrame footprint s t →
    OrdinaryWordWrite t (a.b.work .linuxRV + 16) (a.physical (a.b.work .linuxRV + 16))

end Quic.OnLossTimer.RISCV64
