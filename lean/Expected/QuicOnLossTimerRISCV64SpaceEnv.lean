import Expected.QuicOnLossTimerRISCV64SpaceRun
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

def spaceCode (b : Buffers) : Region := ⟨b.child .space,20⟩

open Quic.RISCV64.WordRAM

def spaceScope (p : Buffers) (v : Address) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop :=
  (access = .Load .Data ∧ inside ⟨p.work .linuxRV + 16,8⟩ v n) ∨
    (access = .InstructionFetch () ∧ inside ⟨p.child .space,22⟩ v n)

structure SpaceEnv (a : Invocation) where
  valid : (spaceCode a.b).Valid
  state : a.b.arena.Disjoint (spaceCode a.b)
  stack : (a.b.stack .linuxRV).Disjoint (spaceCode a.b)
  separate : (a.b.code .linuxRV).Disjoint (spaceCode a.b)
  padded : (Region.mk (a.b.child .space) 22).Valid
  aligned : (a.b.child .space).toNat % 4 = 0
  footprint : Nat → Prop
  ordinary : ∀ s, PlatformFrame a s →
    StableOrdinaryRAM s (mapping a s) footprint (spaceScope a.b)
  words : ∀ s, PlatformFrame a s → StableWordRAM s footprint
  reserve : ∀ i < 8, ¬ footprint
    (a.physical (a.b.work .linuxRV + 24 + BitVec.ofNat 64 i)).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ i ∈ Space.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (a.b.child .space + BitVec.ofNat 64 i)
      (Space.RISCV64.imageHalf i) (Space.RISCV64.imageHalf (i+2))

end Quic.OnLossTimer.RISCV64
