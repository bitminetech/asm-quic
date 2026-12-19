import Expected.QuicStreamNewRISCV64Complete
import Expected.QuicPeerStreamRISCV64Platform

noncomputable section
namespace Quic.PeerStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PeerStream.Registered

open Quic.RISCV64.WordRAM

def excluded (a : Invocation) (i : Nat) :=
  ∀ j < 8, i ≠ (a.physical (a.b.childSP .linuxRV - 8) + BitVec.ofNat 64 j).toNat

def indexScope (a : Invocation) (v : Address) (n : Nat)
    (access : MemoryAccessType mem_payload) : Prop :=
  (access = .InstructionFetch () ∧ (n = 2 ∨ n = 4) ∧
    ∃ r ∈ (a.b.inner .linuxRV).images .linuxRV, r.Contains v ∨ r.Contains (v - 2)) ∨
  (access = .Load .Data ∧ n = 8 ∧
    (inside a.b.arena v n ∨ v = a.b.childSP .linuxRV - 16))

structure CreateLease (a : Invocation) : Prop where
  heap : a.input.layout.base.table < a.b.extent
  create : readsImage (mappedRead a.physical a.initial) a.b.create
    (StreamNew.Registered.fetchImage .linuxRV)
  alloc : ∀ i < Quic.AllocSlot.RISCV64.imageBytes.length,
    mappedRead a.physical a.initial (a.b.alloc + BitVec.ofNat 64 i) =
      Quic.AllocSlot.RISCV64.imageBytes[i]!
  indexPlatform : ∀ s, PlatformFrame a s → StableOrdinaryRAM s (mapping a s) (excluded a) (indexScope a)
  indexStore : ∀ s, PlatformFrame a s → StableWordRAM s (excluded a)
  newFetch : ∀ s, PlatformFrame a s → ∀ off ∈ (Quic.StreamNew.Registered.rvSites),
    InitialFetchGranules (mapping a s) s (a.b.create + BitVec.ofNat 64 off)
      (Quic.StreamNew.RISCV64.halfword off) (Quic.StreamNew.RISCV64.halfword (off + 2))
  allocFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.AllocSlot.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (a.b.alloc + BitVec.ofNat 64 off)
      (Quic.AllocSlot.RISCV64.halfword off) (Quic.AllocSlot.RISCV64.halfword (off + 2))
  connFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.ConnIndex.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (a.b.conn + BitVec.ofNat 64 off)
      (Quic.ConnIndex.RISCV64.imageHalf off) (Quic.ConnIndex.RISCV64.imageHalf (off + 2))
  indexFetch : ∀ s, PlatformFrame a s → ∀ off ∈ Quic.StreamIndex.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (a.b.index + BitVec.ofNat 64 off)
      (Quic.StreamIndex.RISCV64.imageHalf off) (Quic.StreamIndex.RISCV64.imageHalf (off + 2))

end Quic.PeerStream.RISCV64
