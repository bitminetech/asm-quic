import Expected.QuicOnStopSendingRISCV64Children
import Expected.QuicOnStopSendingKey


noncomputable section
namespace Quic.OnStopSending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStopSending.Registered


/-- Static stack, code and permission grants. The machine arguments,
    queue ownership and return address are established at the call. -/
structure DropPlatform (a : Invocation) (u : RAMMachine) : Prop where
  layout : StreamDrop.Registered.Geometry .linuxRV (a.b.drop .linuxRV)
  dispatch : StreamDrop.Registered.Dispatch a.calls.drop (a.b.drop .linuxRV) a.calls.receive (mappedRead a.physical u)
  codeAligned : a.calls.drop.actualEntry.toNat % 4 = 0 ∧ a.calls.release.actualEntry.toNat % 4 = 0
  returnAligned : Sail.BitVec.access (StreamDrop.Registered.continuation a.calls.drop) 0 = 0#1
  wrapperCode : readsImage (mappedRead a.physical u) a.calls.drop.actualEntry (StreamDrop.Registered.fetchImage .linuxRV)
  calleeCode : ∀ i < Quic.HeapFree.RISCV64.imageBytes.length,
    mappedRead a.physical u (a.calls.release.actualEntry + BitVec.ofNat 64 i) =
      Quic.HeapFree.RISCV64.imageBytes[i]!
  codeProtected : ∀ v, ((a.b.drop .linuxRV).code .linuxRV).Contains v ∨
    ((a.b.drop .linuxRV).callee .linuxRV).Contains v →
    a.footprint (a.physical v).toNat
  wrapperFetch : ∀ s, ResidentFrame a.footprint (put (put u .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ off ∈ StreamDrop.Registered.rvSites,
    let pc := a.calls.drop.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc (StreamDrop.RISCV64.halfword off) (StreamDrop.RISCV64.halfword (off + 2))
  calleeFetch : ∀ s, ResidentFrame a.footprint (put (put u .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ off ∈ Quic.HeapFree.RISCV64.sites,
    let pc := a.calls.release.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc
      (Quic.HeapFree.RISCV64.halfword off) (Quic.HeapFree.RISCV64.halfword (off + 2))
  writeInjective : ∀ v q n, StreamDrop.RISCV64.canWrite (a.b.drop .linuxRV) v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical q → v + BitVec.ofNat 64 i = q
  writeLinear : ∀ v n, StreamDrop.RISCV64.canWrite (a.b.drop .linuxRV) v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical v + BitVec.ofNat 64 i
  writesApart : ∀ v n, StreamDrop.RISCV64.canWrite (a.b.drop .linuxRV) v n →
    ∀ i < n, ¬ a.footprint (a.physical (v + BitVec.ofNat 64 i)).toNat
  loads : ∀ s, ResidentFrame a.footprint (put (put u .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ v n, StreamDrop.RISCV64.canRead (a.b.drop .linuxRV) v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (a.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (a.physical v)) n false false false).run s =
      .ok (.Ok (mappedBytes (mapping a s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, ResidentFrame a.footprint (put (put u .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ v n, StreamDrop.RISCV64.canWrite (a.b.drop .linuxRV) v n →
    StoreGrant s v (a.physical v) n
  rxCodeAligned : a.calls.receive.receiver.actualEntry.toNat % 4 = 0
  rxReturnAligned : Sail.BitVec.access (StreamDrop.Registered.continuation a.calls.receive.receiver) 0 = 0#1
  rxReceiverCode : readsImage (mappedRead a.physical u) a.calls.receive.receiver.actualEntry
    (StreamDropRx.Registered.fetchImage .linuxRV)
  rxProtectedCode : ∀ v, ((StreamDrop.Registered.receiveBuffers .linuxRV (a.b.drop .linuxRV)).code .linuxRV).Contains v → a.footprint (a.physical v).toNat
  rxReceiverFetch : ∀ s, ResidentFrame a.footprint (put (put u .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ off ∈ StreamDropRx.Registered.rvSites,
    let pc := a.calls.receive.receiver.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc
      (StreamDropRx.RISCV64.halfword off) (StreamDropRx.RISCV64.halfword (off + 2))
  rxWriteInjective : ∀ v q n, StreamDropRx.RISCV64.canWrite (StreamDrop.Registered.receiveBuffers .linuxRV (a.b.drop .linuxRV)) v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical q → v + BitVec.ofNat 64 i = q
  rxWriteLinear : ∀ v n, StreamDropRx.RISCV64.canWrite (StreamDrop.Registered.receiveBuffers .linuxRV (a.b.drop .linuxRV)) v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical v + BitVec.ofNat 64 i
  rxWritesApart : ∀ v n, StreamDropRx.RISCV64.canWrite (StreamDrop.Registered.receiveBuffers .linuxRV (a.b.drop .linuxRV)) v n →
    ∀ i < n, ¬ a.footprint (a.physical (v + BitVec.ofNat 64 i)).toNat
  rxLoads : ∀ s, ResidentFrame a.footprint (put (put u .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ v n, StreamDropRx.RISCV64.canRead (StreamDrop.Registered.receiveBuffers .linuxRV (a.b.drop .linuxRV)) v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (a.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (a.physical v)) n false false false).run s =
      .ok (.Ok (mappedBytes (mapping a s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  rxStores : ∀ s, ResidentFrame a.footprint (put (put u .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ v n, StreamDropRx.RISCV64.canWrite (StreamDrop.Registered.receiveBuffers .linuxRV (a.b.drop .linuxRV)) v n →
    StoreGrant s v (a.physical v) n

def DropLease (a : Invocation) := ∀ u : RAMMachine,
  PlatformFrame a u →
    DropPlatform a u

end Quic.OnStopSending.RISCV64
