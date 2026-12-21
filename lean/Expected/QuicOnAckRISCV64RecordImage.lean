import Expected.QuicOnAckRISCV64Platform
import Expected.QuicRecordAtRVBaseline

noncomputable section
namespace Quic.OnAck.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.TPRead.Registered (readsImage)

def recordText (b : Buffers) : Region := ⟨b.child .recordAt,44⟩

open Quic.RISCV64.WordRAM

def recordRAMScope (b : Buffers) (v : Address) (n : Nat) (access : MemoryAccessType mem_payload) :=
  (access = .Load .Data ∧ (inside ⟨b.fp .linuxRV + 160,8⟩ v n ∨ inside b.state v n)) ∨
  (access = .InstructionFetch () ∧ inside ⟨b.child .recordAt,44⟩ v n)

structure RecordImage (a : Invocation) where
  padded : (Region.mk (a.b.child .recordAt) 44).Valid
  aligned : (a.b.child .recordAt).toNat % 4 = 0
  fixed : ∀ v, (recordText a.b).Contains v → untouched .linuxRV a.b v
  executable : ∀ v, (recordText a.b).Contains v → a.executable v
  footprint : Nat → Prop
  ordinary : ∀ s, PlatformFrame a s →
    StableOrdinaryRAM s (mapping a s) footprint (recordRAMScope a.b)
  words : ∀ s, PlatformFrame a s → StableWordRAM s footprint
  reserve : ∀ i < 8, ¬ footprint (a.physical (a.b.fp .linuxRV + 168 + BitVec.ofNat 64 i)).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ i ∈ RecordAt.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (a.b.child .recordAt + BitVec.ofNat 64 i)
      (RecordAt.RISCV64.imageHalf i) (RecordAt.RISCV64.highHalf (mapping a s) (a.b.child .recordAt) i)
  padding : ∀ s, PlatformFrame a s →
    mappedBytes (mapping a s) (a.b.child .recordAt + 42) 2 = 0x0013

def recordRaw (s t : RAMMachine) : Prop :=
  (RecordAt.RISCV64.retireSteps 15).run s = .ok true t

end Quic.OnAck.RISCV64
