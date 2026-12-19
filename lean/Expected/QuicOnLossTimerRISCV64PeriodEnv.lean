import Expected.QuicOnLossTimerRISCV64Platform
import Expected.QuicPTOPeriodUncappedRISCV64Baseline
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
open Quic.PTOPeriodUncapped.RISCV64 (allOffsets highHalf)

def periodCode (b : Buffers) : Region := ⟨b.child .period,102⟩

def periodScope (p : Buffers) (v : Address) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop :=
  (access = .Load .Data ∧
    (inside ⟨p.work .linuxRV,8⟩ v n ∨ inside ⟨p.connection,2520⟩ v n)) ∨
    (access = .InstructionFetch () ∧ inside (periodCode p) v n)

structure PeriodEnv (a : Invocation) where
  valid : (periodCode a.b).Valid
  state : a.b.arena.Disjoint (periodCode a.b)
  stack : (a.b.stack .linuxRV).Disjoint (periodCode a.b)
  separate : (a.b.code .linuxRV).Disjoint (periodCode a.b)
  aligned : (a.b.child .period).toNat % 2 = 0
  footprint : Nat → Prop
  ordinary : ∀ s, PlatformFrame a s →
    StableOrdinaryRAM s (mapping a s) footprint (periodScope a.b)
  words : ∀ s, PlatformFrame a s → StableWordRAM s footprint
  reserve : ∀ i < 8, ¬ footprint
    (a.physical (a.b.work .linuxRV + 8 + BitVec.ofNat 64 i)).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ i ∈ allOffsets,
    InitialFetchGranules (mapping a s) s (a.b.child .period + BitVec.ofNat 64 i)
      (Quic.PTOPeriodUncapped.RISCV64.halfword i) (highHalf (mapping a s) (a.b.child .period) i)
  tail : ∀ s, PlatformFrame a s → mappedBytes (mapping a s) (a.b.child .period + 100) 2 = 0x0013#16

end Quic.OnLossTimer.RISCV64
