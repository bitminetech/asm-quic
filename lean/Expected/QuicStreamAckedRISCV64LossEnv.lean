import Models.RISCV64Resident
import Expected.QuicStreamAckedRISCV64Insert
import Expected.QuicStreamAckedRecovery
import Expected.QuicStreamLostRISCV64


noncomputable section

namespace Quic.StreamAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

variable {l : Load .linuxRV} {d : Children l}

def lossOffset (a : Invocation) := (request (mappedBytesView a.physical a.initial) (buffers a)).stream

def lossBuffers (a : Invocation) := lossLayout (buffers a) .linuxRV (lossOffset a)

structure lossFrame (a : Invocation) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ StreamLoss.RVBody.scratch r → r ∉ StreamLoss.RVBody.saved →
    a.initial.regs.get? r = s.regs.get? r
  ram : ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?
  retains : RetainsRAM a.initial s

def lostList (a : Invocation) := (lossBuffers a).state + 128

structure LossEnv (a : Invocation) (d : Children l) : Prop where
  image : StreamLoss.Registered.Holds (mappedBytesView a.physical a.initial) ((lossBuffers a).code .linuxRV)
    (StreamLost.Linked.text .linuxRV)
  protectedText : ∀ v, ((lossBuffers a).code .linuxRV).Contains v ∨
    ((lossBuffers a).callee .linuxRV).Contains v → a.footprint (a.physical v).toNat
  live : ∀ s, lossFrame a s →
    s.regs.get? .cur_privilege = some .User ∧
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  translation : ∀ s, lossFrame a s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  loads : ∀ s, lossFrame a s → ∀ v n, canRead (buffers a) v n →
    (translateAddr (.Virtaddr v) (.Load .Data)).run s =
      .ok (.Ok (.Physaddr (a.physical v), .PBMT_PMA, ())) s ∧
    (mem_read (.Load .Data) .PBMT_PMA (.Physaddr (a.physical v)) n false false false).run s =
      .ok (.Ok (mappedBytes (mapping a s) v n)) s ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s ∧
    (split_on_page_boundary v n).run s = .ok (n, 0) s
  stores : ∀ s, lossFrame a s → ∀ v n, canWrite (buffers a) v n →
    StoreGrant s v (a.physical v) n
  listValid : (Region.mk (a.physical (lostList a)) 72).Valid
  listLinear : ∀ i < 72, a.physical (lostList a + BitVec.ofNat 64 i) =
    a.physical (lostList a) + BitVec.ofNat 64 i
  listCount : ∀ s, lossFrame a s →
    OrdinaryByteWrite s (lostList a) (a.physical (lostList a))
  listWords : ∀ s, lossFrame a s → ∀ i, i+8 ≤ 72 → i % 8 = 0 →
    Quic.RISCV64.WordRAM.OrdinaryWordWrite s (lostList a + BitVec.ofNat 64 i)
      (a.physical (lostList a) + BitVec.ofNat 64 i)
  wrapperFetch : ∀ s, lossFrame a s → ∀ off ∈ StreamLost.Linked.rvOffsets,
    InitialFetchGranules (mapping a s) s (StreamLoss.Registered.Offset (lossBuffers a).entry off)
      (StreamLoss.RVBody.halfword off) (StreamLoss.RVBody.halfword (off+2))
  childFetch : ∀ s, lossFrame a s → ∀ off ∈ RangesAdd.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s (StreamLoss.Registered.Offset (lossBuffers a).target off)
      (RangesAdd.RISCV64.halfword off) (RangesAdd.RISCV64.halfword (off+2))

end Quic.StreamAcked.RISCV64
