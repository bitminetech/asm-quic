import Expected.QuicOnResetStreamRISCV64Children
import Expected.QuicOnResetStreamKey


noncomputable section
namespace Quic.OnResetStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnResetStream.Registered


/-- Code images and instruction fetch grants. The machine arguments,
    queue ownership and return address are established at the call. -/
structure DropPlatform (a : Invocation) (u : RAMMachine) : Prop where
  wrapperCode : readsImage (mappedRead a.physical u) a.calls.drop.actualEntry (StreamDropRx.Registered.fetchImage .linuxRV)
  calleeCode : ∀ i < Quic.HeapFree.RISCV64.imageBytes.length,
    mappedRead a.physical u (a.calls.release.actualEntry + BitVec.ofNat 64 i) =
      Quic.HeapFree.RISCV64.imageBytes[i]!
  wrapperFetch : ∀ s, ResidentFrame a.footprint (put (put u .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ off ∈ StreamDropRx.Registered.rvSites,
    let pc := a.calls.drop.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc (StreamDropRx.RISCV64.halfword off) (StreamDropRx.RISCV64.halfword (off + 2))
  calleeFetch : ∀ s, ResidentFrame a.footprint (put (put u .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ off ∈ Quic.HeapFree.RISCV64.sites,
    let pc := a.calls.release.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc
      (Quic.HeapFree.RISCV64.halfword off) (Quic.HeapFree.RISCV64.halfword (off + 2))
def DropLease (a : Invocation) := ∀ u : RAMMachine,
  PlatformFrame a u →
    DropPlatform a u

end Quic.OnResetStream.RISCV64
