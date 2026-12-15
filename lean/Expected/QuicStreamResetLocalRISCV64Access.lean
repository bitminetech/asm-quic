import Expected.QuicStreamResetLocalRISCV64Entry
import Expected.QuicStreamResetLocalSite

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

/-- Static load and memory permissions for the drop, receiver and allocator.
    No assumptions are made about the outcome of any of these calls. -/
structure Access (a : Invocation) (d : D.Links .linuxRV) : Prop where
  site : Site (buffers a) a.callee (mappedRead a.physical a.initial)
  dispatch : D.Dispatch a.callee ((buffers a).drop .linuxRV) d (mappedRead a.physical a.initial)
  codeAligned : a.callee.actualEntry.toNat % 4 = 0 ∧ a.heapLoad.actualEntry.toNat % 4 = 0
  returnAligned : Sail.BitVec.access (continuation a.callee) 0 = 0#1
  wrapperCode : readsImage (mappedRead a.physical a.initial) a.callee.actualEntry (StreamDrop.Registered.fetchImage .linuxRV)
  calleeCode : ∀ i < Quic.HeapFree.RISCV64.imageBytes.length,
    mappedRead a.physical a.initial (a.heapLoad.actualEntry + BitVec.ofNat 64 i) =
      Quic.HeapFree.RISCV64.imageBytes[i]!
  codeProtected : ∀ v, (((buffers a).drop .linuxRV).code .linuxRV).Contains v ∨
    (((buffers a).drop .linuxRV).callee .linuxRV).Contains v →
    a.footprint (a.physical v).toNat
  wrapperFetch : ∀ s, CallFrame a s → ∀ off ∈ StreamDrop.Registered.rvSites,
    let pc := a.callee.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc (StreamDrop.RISCV64.halfword off) (StreamDrop.RISCV64.halfword (off + 2))
  calleeFetch : ∀ s, CallFrame a s → ∀ off ∈ Quic.HeapFree.RISCV64.sites,
    let pc := a.heapLoad.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc
      (Quic.HeapFree.RISCV64.halfword off) (Quic.HeapFree.RISCV64.halfword (off + 2))
  writeInjective : ∀ v q n, StreamDrop.RISCV64.canWrite ((buffers a).drop .linuxRV) v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical q → v + BitVec.ofNat 64 i = q
  writeLinear : ∀ v n, StreamDrop.RISCV64.canWrite ((buffers a).drop .linuxRV) v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical v + BitVec.ofNat 64 i
  writesApart : ∀ v n, StreamDrop.RISCV64.canWrite ((buffers a).drop .linuxRV) v n →
    ∀ i < n, ¬ a.footprint (a.physical (v + BitVec.ofNat 64 i)).toNat
  loads : ∀ s, CallFrame a s → ∀ v n, StreamDrop.RISCV64.canRead ((buffers a).drop .linuxRV) v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (a.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (a.physical v)) n false false false).run s =
      .ok (.Ok (mappedBytes (mapping a s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, CallFrame a s → ∀ v n, StreamDrop.RISCV64.canWrite ((buffers a).drop .linuxRV) v n →
    StoreGrant s v (a.physical v) n
  rxCodeAligned : d.receiver.actualEntry.toNat % 4 = 0
  rxReturnAligned : Sail.BitVec.access (continuation d.receiver) 0 = 0#1
  rxReceiverCode : readsImage (mappedRead a.physical a.initial) d.receiver.actualEntry
    (StreamDropRx.Registered.fetchImage .linuxRV)
  rxProtectedCode : ∀ v, ((D.receiveBuffers .linuxRV ((buffers a).drop .linuxRV)).code .linuxRV).Contains v → a.footprint (a.physical v).toNat
  rxReceiverFetch : ∀ s, CallFrame a s → ∀ off ∈ StreamDropRx.Registered.rvSites,
    let pc := d.receiver.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc
      (StreamDropRx.RISCV64.halfword off) (StreamDropRx.RISCV64.halfword (off + 2))
  rxWriteInjective : ∀ v q n, StreamDropRx.RISCV64.canWrite (D.receiveBuffers .linuxRV ((buffers a).drop .linuxRV)) v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical q → v + BitVec.ofNat 64 i = q
  rxWriteLinear : ∀ v n, StreamDropRx.RISCV64.canWrite (D.receiveBuffers .linuxRV ((buffers a).drop .linuxRV)) v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical v + BitVec.ofNat 64 i
  rxWritesApart : ∀ v n, StreamDropRx.RISCV64.canWrite (D.receiveBuffers .linuxRV ((buffers a).drop .linuxRV)) v n →
    ∀ i < n, ¬ a.footprint (a.physical (v + BitVec.ofNat 64 i)).toNat
  rxLoads : ∀ s, CallFrame a s → ∀ v n, StreamDropRx.RISCV64.canRead (D.receiveBuffers .linuxRV ((buffers a).drop .linuxRV)) v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (a.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (a.physical v)) n false false false).run s =
      .ok (.Ok (mappedBytes (mapping a s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  rxStores : ∀ s, CallFrame a s → ∀ v n, StreamDropRx.RISCV64.canWrite (D.receiveBuffers .linuxRV ((buffers a).drop .linuxRV)) v n →
    StoreGrant s v (a.physical v) n

structure Ready (l : Load .linuxRV) (a : Invocation) : Prop where
  loaded : Loaded l a
  access : ∃ d, Access a d

end Quic.StreamResetLocal.RISCV64
