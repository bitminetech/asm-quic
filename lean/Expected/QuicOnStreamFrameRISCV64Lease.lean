import Expected.QuicOnStreamFrameRISCV64Children


noncomputable section
namespace Quic.OnStreamFrame.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamFrame.Registered


/-- Code images and instruction fetch grants. The machine arguments,
    queue ownership and return address are established at the call. -/
structure SegmentPlatform (a : Invocation) (u : RAMMachine) : Prop where
  wrapperCode : readsImage (mappedRead a.physical u) a.calls.segment.actualEntry (SegmentAdd.Registered.fetchImage .linuxRV)
  calleeCode : ∀ i < Quic.HeapAlloc.RISCV64.imageBytes.length,
    mappedRead a.physical u (a.calls.alloc.actualEntry + BitVec.ofNat 64 i) =
      Quic.HeapAlloc.RISCV64.imageBytes[i]!
  wrapperFetch : ∀ off ∈ SegmentAdd.Registered.rvSites,
    let pc := a.calls.segment.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a u) u pc
      (SegmentAdd.RISCV64.halfword off) (SegmentAdd.RISCV64.halfword (off + 2))
  calleeFetch : ∀ off ∈ Quic.HeapAlloc.RISCV64.sites,
    let pc := a.calls.alloc.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a u) u pc
      (Quic.HeapAlloc.RISCV64.halfword off) (Quic.HeapAlloc.RISCV64.halfword (off + 2))

def SegmentLease (a : Invocation) := ∀ u : RAMMachine,
  PlatformFrame a u →
    SegmentPlatform a u

end Quic.OnStreamFrame.RISCV64
