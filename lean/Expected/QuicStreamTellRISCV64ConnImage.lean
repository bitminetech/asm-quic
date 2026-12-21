import Expected.QuicStreamTellRISCV64Platform
import Expected.QuicStreamTellRISCV64ConnCall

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

def connText (b : Buffers) : Region := ⟨b.child .connHandle,52⟩

def connRAMScope (b : Buffers) (v : Address) (n : Nat) (access : MemoryAccessType mem_payload) :=
  (access = .Load .Data ∧ ((v = b.arena + 912 ∧ n = 8) ∨ (v = b.connection ∧ n = 4))) ∨
  (access = .InstructionFetch () ∧ inside (connText b) v n)

structure ConnImage (a : Invocation) where
  valid : (connText a.b).Valid
  aligned : (a.b.child .connHandle).toNat % 4 = 0
  fixed : ∀ v, (connText a.b).Contains v → untouched .linuxRV a.b v
  executable : ∀ v, (connText a.b).Contains v → a.executable v
  ordinary : ∀ s, PlatformFrame a s →
    StableOrdinaryRAM s (mapping a s) a.footprint (connRAMScope a.b)
  words : ∀ s, PlatformFrame a s → StableWordRAM s a.footprint
  fetch : ∀ s, PlatformFrame a s → ∀ i ∈ ConnHandle.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (a.b.child .connHandle + BitVec.ofNat 64 i)
      (ConnHandle.RISCV64.imageHalf i) (ConnHandle.RISCV64.imageHalf (i+2))

end Quic.StreamTell.RISCV64
