import Expected.QuicStreamTellRISCV64Platform
import Expected.QuicStreamTellRISCV64RoomCall

noncomputable section
namespace Quic.StreamTell.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.TPRead.Registered (readsImage)

open Quic.RISCV64.WordRAM

def roomText (b : Buffers) : Region := ⟨b.child .room,48⟩

def roomRAMScope (b : Buffers) (v : Address) (n : Nat) (access : MemoryAccessType mem_payload) :=
  (access = .Load .Data ∧ (v = b.actions ∨ v = b.actions + 16 ∨ v = cell .linuxRV b 136) ∧ n = 8) ∨
  (access = .InstructionFetch () ∧ inside (roomText b) v n)

structure RoomImage (a : Invocation) where
  valid : (roomText a.b).Valid
  aligned : (a.b.child .room).toNat % 4 = 0
  fixed : ∀ v, (roomText a.b).Contains v → untouched .linuxRV a.b v
  executable : ∀ v, (roomText a.b).Contains v → a.executable v
  ordinary : ∀ s, PlatformFrame a s →
    StableOrdinaryRAM s (mapping a s) a.footprint (roomRAMScope a.b)
  words : ∀ s, PlatformFrame a s → StableWordRAM s a.footprint
  fetch : ∀ s, PlatformFrame a s → ∀ i ∈ Room.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (a.b.child .room + BitVec.ofNat 64 i)
      (Room.RISCV64.imageHalf i) (Room.RISCV64.highHalf i)

end Quic.StreamTell.RISCV64
