import Expected.QuicStreamTellRISCV64Platform
import Expected.QuicStreamTellRISCV64StreamCall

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

def streamCode (b : Buffers) : Region := ⟨b.child .streamHandle,56⟩
def innerCode (inner : Load .linuxRV) : Region := ⟨inner.actualEntry,80⟩

def handleStack (b : Buffers) := childSP .linuxRV b - 32

def streamRAMScope (b : Buffers) (inner : Load .linuxRV) (v : Address) (n : Nat)
    (access : MemoryAccessType mem_payload) :=
  (access = .Load .Data ∧
    ((v = b.arena+928 ∧ n = 8) ∨ (v = handleStack b+8 ∧ n = 8) ∨
     (v = handleStack b ∧ n = 8) ∨ (v = b.stream ∧ n = 4))) ∨
  (access = .InstructionFetch () ∧ inside (innerCode inner) v n)

structure StreamImage (a : Invocation) (inner : Load .linuxRV) where
  link : InnerLink inner a.calls
  valid : (streamCode a.b).Valid
  nested : (innerCode inner).Valid
  aligned : (a.b.child .streamHandle).toNat % 4 = 0
  innerAligned : inner.actualEntry.toNat % 4 = 0
  fixed : ∀ v, (streamCode a.b).Contains v ∨ (innerCode inner).Contains v →
    untouched .linuxRV a.b v ∧ a.footprint (a.physical v).toNat
  executable : ∀ v, (streamCode a.b).Contains v ∨ (innerCode inner).Contains v → a.executable v
  ordinary : ∀ s, PlatformFrame a s →
    StableOrdinaryRAM s (mapping a s) a.footprint (streamRAMScope a.b inner)
  words : ∀ s, PlatformFrame a s → StableWordRAM s a.footprint
  fetch : ∀ s, PlatformFrame a s → ∀ i ∈ Handle.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (inner.actualEntry + BitVec.ofNat 64 i)
      (Handle.RISCV64.imageHalf i) (Handle.RISCV64.imageHalf (i+2))
  wrapper : ∀ s t, PlatformFrame a s → PlatformFrame a t → ∀ i < 14,
    InitialFetchGranules (mapping a s) t (a.b.child .streamHandle + BitVec.ofNat 64 (4 * i))
      (StreamHandle.RISCV64.lowHalf i) (StreamHandle.RISCV64.highHalf i)

end Quic.StreamTell.RISCV64
