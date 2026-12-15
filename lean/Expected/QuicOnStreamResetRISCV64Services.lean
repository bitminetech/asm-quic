import Expected.QuicStreamResetLocalRISCV64Complete
import Expected.QuicOnStreamResetBaseline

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

def servicesMapping (pa : Address → Address) (s : RAMMachine) : LinuxMapping :=
  ⟨mappedRead pa s, fun _ => True, fun _ => True⟩

/-- Static image, mapping and permission requirements for reset and its
    nested calls. The handler constructs the argument registers, queue
    ownership, actual return address and live execution state separately. -/
structure Services (ctx : Quic.OnStreamReset.Data .linuxRV) (cpu : RAMMachine)
    (pa : Address → Address) (sealedAt : Nat → Prop) (d : D.Links .linuxRV) : Prop where
  incoming : callerBinding ctx.reset ctx.buffers (mappedRead pa cpu)
  codeAligned : ctx.reset.actualEntry.toNat % 4 = 0 ∧ ctx.drop.actualEntry.toNat % 4 = 0
  returnAligned : Sail.BitVec.access (continuation ctx.reset) 0 = 0#1
  wrapperCode : readsImage (mappedRead pa cpu) ctx.reset.actualEntry (image .linuxRV)
  codeProtected : ∀ v, (ctx.buffers.code .linuxRV).Contains v →
    sealedAt (pa v).toNat
  live : ∀ s, Stable sealedAt (put (put cpu .x1 (reg s .x1)) .x2 (reg s .x2)) s →
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  translation : ∀ s, Stable sealedAt (put (put cpu .x1 (reg s .x1)) .x2 (reg s .x2)) s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  wrapperFetch : ∀ s, Stable sealedAt (put (put cpu .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ off ∈ rvSites,
    let pc := ctx.reset.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (servicesMapping pa s) s pc (halfword off) (halfword (off + 2))
  writeInjective : ∀ v q n, canWrite ctx.buffers v n →
    ∀ i < n, pa (v + BitVec.ofNat 64 i) = pa q → v + BitVec.ofNat 64 i = q
  writeLinear : ∀ v n, canWrite ctx.buffers v n →
    ∀ i < n, pa (v + BitVec.ofNat 64 i) = pa v + BitVec.ofNat 64 i
  writesApart : ∀ v n, canWrite ctx.buffers v n →
    ∀ i < n, ¬ sealedAt (pa (v + BitVec.ofNat 64 i)).toNat
  loads : ∀ s, Stable sealedAt (put (put cpu .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ v n, canRead ctx.buffers v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (pa v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (pa v)) n false false false).run s =
      .ok (.Ok (mappedBytes (servicesMapping pa s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, Stable sealedAt (put (put cpu .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ v n, canWrite ctx.buffers v n →
    StoreGrant s v (pa v) n
  nested_site : Site ctx.buffers ctx.drop (mappedRead pa cpu)
  nested_dispatch : D.Dispatch ctx.drop (ctx.buffers.drop .linuxRV) d (mappedRead pa cpu)
  nested_codeAligned : ctx.drop.actualEntry.toNat % 4 = 0 ∧ ctx.heap.actualEntry.toNat % 4 = 0
  nested_returnAligned : Sail.BitVec.access (continuation ctx.drop) 0 = 0#1
  nested_wrapperCode : readsImage (mappedRead pa cpu) ctx.drop.actualEntry (StreamDrop.Registered.fetchImage .linuxRV)
  nested_calleeCode : ∀ i < Quic.HeapFree.RISCV64.imageBytes.length,
    mappedRead pa cpu (ctx.heap.actualEntry + BitVec.ofNat 64 i) =
      Quic.HeapFree.RISCV64.imageBytes[i]!
  nested_codeProtected : ∀ v, ((ctx.buffers.drop .linuxRV).code .linuxRV).Contains v ∨
    ((ctx.buffers.drop .linuxRV).callee .linuxRV).Contains v →
    sealedAt (pa v).toNat
  nested_wrapperFetch : ∀ s, Stable sealedAt (put (put cpu .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ off ∈ StreamDrop.Registered.rvSites,
    let pc := ctx.drop.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (servicesMapping pa s) s pc (StreamDrop.RISCV64.halfword off) (StreamDrop.RISCV64.halfword (off + 2))
  nested_calleeFetch : ∀ s, Stable sealedAt (put (put cpu .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ off ∈ Quic.HeapFree.RISCV64.sites,
    let pc := ctx.heap.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (servicesMapping pa s) s pc
      (Quic.HeapFree.RISCV64.halfword off) (Quic.HeapFree.RISCV64.halfword (off + 2))
  nested_writeInjective : ∀ v q n, StreamDrop.RISCV64.canWrite (ctx.buffers.drop .linuxRV) v n →
    ∀ i < n, pa (v + BitVec.ofNat 64 i) = pa q → v + BitVec.ofNat 64 i = q
  nested_writeLinear : ∀ v n, StreamDrop.RISCV64.canWrite (ctx.buffers.drop .linuxRV) v n →
    ∀ i < n, pa (v + BitVec.ofNat 64 i) = pa v + BitVec.ofNat 64 i
  nested_writesApart : ∀ v n, StreamDrop.RISCV64.canWrite (ctx.buffers.drop .linuxRV) v n →
    ∀ i < n, ¬ sealedAt (pa (v + BitVec.ofNat 64 i)).toNat
  nested_loads : ∀ s, Stable sealedAt (put (put cpu .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ v n, StreamDrop.RISCV64.canRead (ctx.buffers.drop .linuxRV) v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (pa v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (pa v)) n false false false).run s =
      .ok (.Ok (mappedBytes (servicesMapping pa s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  nested_stores : ∀ s, Stable sealedAt (put (put cpu .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ v n, StreamDrop.RISCV64.canWrite (ctx.buffers.drop .linuxRV) v n →
    StoreGrant s v (pa v) n
  nested_rxCodeAligned : d.receiver.actualEntry.toNat % 4 = 0
  nested_rxReturnAligned : Sail.BitVec.access (continuation d.receiver) 0 = 0#1
  nested_rxReceiverCode : readsImage (mappedRead pa cpu) d.receiver.actualEntry
    (StreamDropRx.Registered.fetchImage .linuxRV)
  nested_rxProtectedCode : ∀ v, ((D.receiveBuffers .linuxRV (ctx.buffers.drop .linuxRV)).code .linuxRV).Contains v → sealedAt (pa v).toNat
  nested_rxReceiverFetch : ∀ s, Stable sealedAt (put (put cpu .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ off ∈ StreamDropRx.Registered.rvSites,
    let pc := d.receiver.actualEntry + BitVec.ofNat 64 off
    InitialFetchGranules (servicesMapping pa s) s pc
      (StreamDropRx.RISCV64.halfword off) (StreamDropRx.RISCV64.halfword (off + 2))
  nested_rxWriteInjective : ∀ v q n, StreamDropRx.RISCV64.canWrite (D.receiveBuffers .linuxRV (ctx.buffers.drop .linuxRV)) v n →
    ∀ i < n, pa (v + BitVec.ofNat 64 i) = pa q → v + BitVec.ofNat 64 i = q
  nested_rxWriteLinear : ∀ v n, StreamDropRx.RISCV64.canWrite (D.receiveBuffers .linuxRV (ctx.buffers.drop .linuxRV)) v n →
    ∀ i < n, pa (v + BitVec.ofNat 64 i) = pa v + BitVec.ofNat 64 i
  nested_rxWritesApart : ∀ v n, StreamDropRx.RISCV64.canWrite (D.receiveBuffers .linuxRV (ctx.buffers.drop .linuxRV)) v n →
    ∀ i < n, ¬ sealedAt (pa (v + BitVec.ofNat 64 i)).toNat
  nested_rxLoads : ∀ s, Stable sealedAt (put (put cpu .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ v n, StreamDropRx.RISCV64.canRead (D.receiveBuffers .linuxRV (ctx.buffers.drop .linuxRV)) v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (pa v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (pa v)) n false false false).run s =
      .ok (.Ok (mappedBytes (servicesMapping pa s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  nested_rxStores : ∀ s, Stable sealedAt (put (put cpu .x1 (reg s .x1)) .x2 (reg s .x2)) s → ∀ v n, StreamDropRx.RISCV64.canWrite (D.receiveBuffers .linuxRV (ctx.buffers.drop .linuxRV)) v n →
    StoreGrant s v (pa v) n

end Quic.StreamResetLocal.RISCV64
