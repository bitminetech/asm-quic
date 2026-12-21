import Expected.QuicConnTellRISCV64Platform
import Expected.QuicConnTellRISCV64LookupCall

noncomputable section
namespace Quic.ConnTell.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.ConnTell.Registered
open Quic.TPRead.Registered (readsImage)

open Quic.RISCV64.WordRAM

def lookupText (b : Buffers) : Region := ⟨b.child .streamAt,20⟩

def lookupRAMScope (b : Buffers) (v : Address) (n : Nat) (access : MemoryAccessType mem_payload) :=
  (access = .Load .Data ∧ ((v = b.arena + 928 ∧ n = 8) ∨ (v = scratchAt .linuxRV b 16 ∧ n = 8))) ∨
  (access = .InstructionFetch () ∧ (n = 2 ∨ n = 4) ∧ ((lookupText b).Contains v ∨ (lookupText b).Contains (v-2)))

structure LookupImage (a : Invocation) where
  valid : (lookupText a.b).Valid
  aligned : (a.b.child .streamAt).toNat % 4 = 0
  fixed : ∀ v, (lookupText a.b).Contains v → untouched .linuxRV a.b v
  executable : ∀ v, (lookupText a.b).Contains v → a.executable v
  ordinary : ∀ s, PlatformFrame a s →
    StableOrdinaryRAM s (mapping a s) a.footprint (lookupRAMScope a.b)
  words : ∀ s, PlatformFrame a s → StableWordRAM s a.footprint
  fetch : ∀ s, PlatformFrame a s → ∀ i ∈ StreamAt.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (a.b.child .streamAt + BitVec.ofNat 64 i)
      (StreamAt.RISCV64.imageHalf i) (StreamAt.RISCV64.imageHalf (i+2))

end Quic.ConnTell.RISCV64
