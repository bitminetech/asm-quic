import Expected.QuicPacketBuildRISCV64Platform
import Expected.QuicSpaceRV

noncomputable section
namespace Quic.PacketBuild.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.TPRead.Registered (readsImage)

def spaceText (b : Buffers) : Region := ⟨b.child .space,20⟩

open Quic.RISCV64.WordRAM

def spaceRAMScope (b : Buffers) (v : Address) (n : Nat) (access : MemoryAccessType mem_payload) :=
  (access = .Load .Data ∧ v = b.fp .linuxRV + 160 ∧ n = 8) ∨
  (access = .InstructionFetch () ∧ inside ⟨b.child .space,22⟩ v n)

structure SpaceImage (a : Invocation) where
  padded : (Region.mk (a.b.child .space) 22).Valid
  aligned : (a.b.child .space).toNat % 4 = 0
  fixed : ∀ v, (spaceText a.b).Contains v → untouched .linuxRV a.b v
  executable : ∀ v, (spaceText a.b).Contains v → a.executable v
  footprint : Nat → Prop
  ordinary : ∀ s, PlatformFrame a s →
    StableOrdinaryRAM s (mapping a s) footprint (spaceRAMScope a.b)
  words : ∀ s, PlatformFrame a s → StableWordRAM s footprint
  reserve : ∀ i < 8, ¬ footprint (a.physical (a.b.fp .linuxRV + 168 + BitVec.ofNat 64 i)).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ i ∈ Space.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (a.b.child .space + BitVec.ofNat 64 i)
      (Space.RISCV64.imageHalf i) (Space.RISCV64.imageHalf (i+2))

def spaceRaw (s t : RAMMachine) : Prop :=
  (Space.RISCV64.retireSteps 7).run s = .ok true t

end Quic.PacketBuild.RISCV64
