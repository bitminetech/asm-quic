import Expected.QuicStreamTellRelease
import Expected.QuicStreamTellRISCV64Platform
import Expected.QuicStreamFreeRISCV64

noncomputable section
namespace Quic.StreamTell.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile Public)

open Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (mappedRead)
open Quic.HeapFree.Registered (inside)

def releaseMapping (a : Invocation) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead a.physical s,fun _ => True,fun _ => True⟩

def lookupAt (a : Invocation) := childSP .linuxRV a.b - 24

def outsideLookup (a : Invocation) (i : Nat) :=
  ∀ j < 8, i ≠ (a.physical (lookupAt a) + BitVec.ofNat 64 j).toNat

def lookupAccess (a : Invocation) (deps : Dependencies .linuxRV) (v : Address) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop :=
  (access = .InstructionFetch () ∧ (n = 2 ∨ n = 4) ∧
    ∃ r ∈ (releaseArgs .linuxRV a.b a.calls deps).images .linuxRV, r.Contains v ∨ r.Contains (v-2)) ∨
  (access = .Load .Data ∧ n = 8 ∧
    (inside a.b.state v n ∨ v = childSP .linuxRV a.b - 32))

structure ReleaseImage (a : Invocation) (deps : Dependencies .linuxRV) : Prop where
  span : ReleaseSpan .linuxRV a.b a.calls deps
  protectedCode : ∀ r ∈ (releaseArgs .linuxRV a.b a.calls deps).images .linuxRV, ∀ v, r.Contains v → a.footprint (a.physical v).toNat
  wrapper : StreamFree.Registered.readsImage (mappedRead a.physical a.initial) (a.b.child .release)
    (StreamFree.Registered.fetchImage .linuxRV)
  callee : ∀ i < Quic.HeapFree.RISCV64.imageBytes.length,
    mappedRead a.physical a.initial (deps.send.actualEntry + BitVec.ofNat 64 i) =
      Quic.HeapFree.RISCV64.imageBytes[i]!
  lookup : ∀ s, PlatformFrame a s →
    StableOrdinaryRAM s (releaseMapping a s) (outsideLookup a) (lookupAccess a deps)
  word : ∀ s, PlatformFrame a s → StableWordRAM s (outsideLookup a)
  store : ∀ s, PlatformFrame a s → OrdinaryWordWrite s (lookupAt a) (a.physical (lookupAt a))
  wrapperAligned : (a.b.child .release).toNat % 4 = 0
  wrapperFetch : ∀ s, PlatformFrame a s → ∀ off ∈ StreamFree.Registered.rvSites,
    InitialFetchGranules (releaseMapping a s) s ((a.b.child .release) + BitVec.ofNat 64 off)
      (Quic.StreamFree.RISCV64.halfword off) (Quic.StreamFree.RISCV64.halfword (off+2))
  calleeAligned : deps.send.actualEntry.toNat % 4 = 0
  calleeFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.HeapFree.RISCV64.sites,
    InitialFetchGranules (releaseMapping a s) s (deps.send.actualEntry + BitVec.ofNat 64 off)
      (Quic.HeapFree.RISCV64.halfword off) (Quic.HeapFree.RISCV64.halfword (off+2))
  connAligned : deps.conn.actualEntry.toNat % 4 = 0
  connFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.ConnAt.RISCV64.offsets,
    InitialFetchGranules (releaseMapping a s) s (deps.conn.actualEntry + BitVec.ofNat 64 off)
      (Quic.ConnAt.RISCV64.imageHalf off) (Quic.ConnAt.RISCV64.imageHalf (off+2))
  indexAligned : deps.index.actualEntry.toNat % 4 = 0
  indexFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.StreamIndex.RISCV64.offsets,
    InitialFetchGranules (releaseMapping a s) s (deps.index.actualEntry + BitVec.ofNat 64 off)
      (Quic.StreamIndex.RISCV64.imageHalf off) (Quic.StreamIndex.RISCV64.imageHalf (off+2))
  slotAligned : deps.slot.actualEntry.toNat % 4 = 0
  slotFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.StreamAt.RISCV64.offsets,
    InitialFetchGranules (releaseMapping a s) s (deps.slot.actualEntry + BitVec.ofNat 64 off)
      (Quic.StreamAt.RISCV64.imageHalf off) (Quic.StreamAt.RISCV64.imageHalf (off+2))


def releaseRun (a : Invocation) (deps : Dependencies .linuxRV) (s t : RAMMachine) : Prop :=
  ∃ es, StreamFree.Registered.Runs Quic.StreamFree.RISCV64.engine .linuxRV (releaseArgs .linuxRV a.b a.calls deps) s es t

def releaseWitness (a : Invocation) (deps : Dependencies .linuxRV) (s t : RAMMachine) (es : ReleaseLog) : Prop :=
  ∃ child : Quic.StreamFree.RISCV64.Invocation, child.initial = s ∧ child.extent = a.b.extent ∧ child.calls = deps ∧
    child.physical = a.physical ∧ child.footprint = a.footprint ∧
    Quic.StreamFree.RISCV64.Loaded (a.calls (releaseSite .linuxRV)) child ∧
    (Quic.StreamFree.RISCV64.machine).model.run (a.calls (releaseSite .linuxRV)) child es t ∧
    (Quic.StreamFree.RISCV64.machine).model.callsValid (a.calls (releaseSite .linuxRV)) child es t

def releaseChildren (a : Invocation) (deps : Dependencies .linuxRV) (rest : Children RAMMachine) :=
  withRelease rest (releaseRun a deps) (releaseWitness a deps)

end Quic.StreamTell.RISCV64
