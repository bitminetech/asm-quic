import Expected.QuicStreamDropWindow
import Expected.QuicStreamDropRISCV64
import Expected.QuicStreamDropRxRISCV64
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.StreamDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

/-- Additional loading and memory grants for the nested receive path. -/
structure Access (l : Load .linuxRV) (a : Invocation) (d : Links .linuxRV) : Prop where
  dispatch : Dispatch l (buffers a) d (mappedRead a.physical a.initial)
  codeAligned : d.receiver.actualEntry.toNat % 4 = 0
  returnAligned : Sail.BitVec.access (continuation d.receiver) 0 = 0#1
  receiverCode : readsImage (mappedRead a.physical a.initial) d.receiver.actualEntry
    (StreamDropRx.Registered.fetchImage .linuxRV)
  protectedCode : ∀ v, ((receiveBuffers .linuxRV (buffers a)).code .linuxRV).Contains v → a.footprint (a.physical v).toNat
  receiverFetch : ∀ s, CallFrame a s → ∀ off ∈ StreamDropRx.Registered.rvSites,
    let pc := d.receiver.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (mapping a s) s pc
      (StreamDropRx.RISCV64.halfword off) (StreamDropRx.RISCV64.halfword (off + 2))
  writeInjective : ∀ v q n, StreamDropRx.RISCV64.canWrite (receiveBuffers .linuxRV (buffers a)) v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical q → v + BitVec.ofNat 64 i = q
  writeLinear : ∀ v n, StreamDropRx.RISCV64.canWrite (receiveBuffers .linuxRV (buffers a)) v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical v + BitVec.ofNat 64 i
  writesApart : ∀ v n, StreamDropRx.RISCV64.canWrite (receiveBuffers .linuxRV (buffers a)) v n →
    ∀ i < n, ¬ a.footprint (a.physical (v + BitVec.ofNat 64 i)).toNat
  loads : ∀ s, CallFrame a s → ∀ v n, StreamDropRx.RISCV64.canRead (receiveBuffers .linuxRV (buffers a)) v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (a.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (a.physical v)) n false false false).run s =
      .ok (.Ok (mappedBytes (mapping a s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, CallFrame a s → ∀ v n, StreamDropRx.RISCV64.canWrite (receiveBuffers .linuxRV (buffers a)) v n →
    StoreGrant s v (a.physical v) n

end Quic.StreamDrop.RISCV64
