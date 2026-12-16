import Models.RISCV64Resident
import Expected.QuicRefLostRISCV64Entry
import Expected.QuicRefLostLossLink
import Expected.QuicStreamLostRISCV64

noncomputable section

namespace Quic.RefLost.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered


open Quic.StreamLoss.RVBody (scratch saved)

/-- The same ordinary mapping must remain available when the subroutine
    changes integer registers and memory outside the protected footprint. -/
structure lossStable (a : Invocation) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ scratch r → r ∉ saved → a.initial.regs.get? r = s.regs.get? r
  ram : ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?
  retains : RetainsRAM a.initial s

structure LossMapping (a : Invocation) (b : StreamLoss.Registered.Buffers) : Prop where
  code : ∀ r ∈ [b.code .linuxRV,b.callee .linuxRV], ∀ v, r.Contains v →
    a.footprint (a.physical v).toNat
  live : ∀ s, lossStable a s →
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  translation : ∀ s, lossStable a s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  wrapperFetch : ∀ s, lossStable a s → ∀ off ∈ Quic.StreamLost.Linked.rvOffsets,
    InitialFetchGranules (mapping a s) s (StreamLoss.Registered.Offset b.entry off) (StreamLoss.RVBody.halfword off) (StreamLoss.RVBody.halfword (off+2))
  childFetch : ∀ s, lossStable a s → ∀ off ∈ RangesAdd.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (StreamLoss.Registered.Offset b.target off)
      (RangesAdd.RISCV64.halfword off) (RangesAdd.RISCV64.halfword (off+2))
  listValid : (Region.mk (a.physical (b.state+128)) 72).Valid
  listLinear : ∀ i < 72, a.physical (b.state+128 + BitVec.ofNat 64 i) =
    a.physical (b.state+128) + BitVec.ofNat 64 i
  listCount : ∀ s, lossStable a s →
    OrdinaryByteWrite s (b.state+128) (a.physical (b.state+128))
  listWords : ∀ s, lossStable a s → ∀ i, i+8 ≤ 72 → i % 8 = 0 →
    Quic.RISCV64.WordRAM.OrdinaryWordWrite s (b.state+128 + BitVec.ofNat 64 i)
      (a.physical (b.state+128) + BitVec.ofNat 64 i)
  writeInjective : ∀ v q n, StreamLoss.RVBody.canWrite b v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical q → v + BitVec.ofNat 64 i = q
  writeLinear : ∀ v n, StreamLoss.RVBody.canWrite b v n →
    ∀ i < n, a.physical (v + BitVec.ofNat 64 i) = a.physical v + BitVec.ofNat 64 i
  writesApart : ∀ v n, StreamLoss.RVBody.canWrite b v n →
    ∀ i < n, ¬ a.footprint (a.physical (v + BitVec.ofNat 64 i)).toNat
  loads : ∀ s, lossStable a s → ∀ v n, StreamLoss.RVBody.canRead b v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (a.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (a.physical v)) n false false false).run s =
      .ok (.Ok (mappedBytes (mapping a s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, lossStable a s → ∀ v n, StreamLoss.RVBody.canWrite b v n → StoreGrant s v (a.physical v) n

structure StreamEnv {l : Load .linuxRV} {d : Children l}
    (a : Invocation) (z : LossLink d) where
  loan : StreamLoss.Registered.Loan
  code : StreamCode z (buffers a) loan
  body : ∀ s, CallFrame a s → StreamLoss.Registered.Holds (mappedBytesView a.physical s)
    (streamText d) (StreamLost.Linked.text .linuxRV)
  mapped : ∀ off, inside (buffers a).ram ((buffers a).state+off) 352 →
    ((buffers a).state+off).toNat % 8 = 0 → LossMapping a (streamBuffers z (buffers a) off)

end Quic.RefLost.RISCV64
