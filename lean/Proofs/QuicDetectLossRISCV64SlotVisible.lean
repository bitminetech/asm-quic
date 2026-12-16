import Expected.QuicDetectLossPublic
import Expected.QuicDetectLossRISCV64Checked
import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64Visible
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

variable {z : Deployment l a}

open Quic.HeapFree.Registered (Access)
variable {i : Nat} {item : Expected.Slot} {rows : List HistoryEntry} {row : HistoryEntry}


variable {b : Invocation} {l' : Load .linuxRV} {y : Deployment l' b}

variable {m n : Nat} {other : Expected.Slot} {pkt r : Packet}

theorem slot_words (valid : a.input.x.space ≤ 2) (high : a.input.x.largestAcked = some m)
    (pos : a.input.x.occupied[i]? = some item) (live : item.live = some pkt) :
    largest a = BitVec.ofNat 64 m ∧ packetNumberW a.input item = BitVec.ofNat 64 pkt.number ∧
    packetTimeW a.input item = stamp pkt ∧ candidateW a.input item = due a.input.x pkt := by
  have hi : (largest a).toNat = m := a.input.ackValue valid high
  obtain ⟨_,number,sent⟩ := a.input.packetValues valid pos live
  unfold candidateW due stamp
  rw [← hi,← number,← sent]
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,eq_self_iff_true,and_self]

namespace matching
variable (eq : matching a b)
include eq

theorem slot (va : a.input.x.space ≤ 2) (vb : b.input.x.space ≤ 2)
    (ha : a.input.x.largestAcked = some m) (hb : b.input.x.largestAcked = some n)
    (pa : a.input.x.occupied[i]? = some item) (pb : b.input.x.occupied[i]? = some other) :
    retireSlot a.input.x item = retireSlot b.input.x other ∧
    slotTrace a i item m = slotTrace b i other n := by
  have h := Agrees.slots eq ha hb pa pb
  have inspect : inspectTrace (buffers a) item = inspectTrace (buffers b) other := by
    simp only [inspectTrace,slotPtr,h.offset,eq.layout]
  cases la : item.live with
  | none =>
    have lb := h.live.mp la
    simp only [retireSlot,la,lb,Option.any_none,slotTrace,inspect,eq_self_iff_true,and_self]
  | some x =>
    cases lb : other.live with
    | none => exact absurd ((h.live.mpr lb).symm.trans la) (by simp)
    | some y =>
      have k := h.packet la lb
      obtain ⟨ma,na,ta,da⟩ := slot_words va ha pa la
      obtain ⟨mb,nb,tb,db⟩ := slot_words vb hb pb lb
      have first : liveSlotTrace a i item m x = liveSlotTrace b i other n y := by
        simp only [liveSlotTrace,eq.layout,eq.ptr,selectionTrace,k.space,k.newer,slotPtr,h.offset,
          k.select,decisionTrace,ma,mb,na,nb,k.gap,(Agrees.timing eq).sentinel,k.lost,
          pendingTrace,da,db,ta,tb,k.overflow,k.pending]
      have last (lost : clearSlot a.input.x x = true) : lostTrace a i item x = lostTrace b i other y := by
        have flags : lossFlagsTrace a i item x = lossFlagsTrace b i other y := by
          simp only [lossFlagsTrace,eq.layout,k.flight,updateLatestTrace,ta,tb,k.latest]
        unfold lostTrace
        rw [flags,eq.layout,eq.conn,← k.elicits,← k.sample]
        by_cases skip : x.ackEliciting = false
        · rw [if_pos skip,if_pos skip]
        rw [if_neg skip,if_neg skip]
        by_cases early : a.input.x.firstRTT.any (· < x.timeSent) = false
        · rw [if_pos early,if_pos early]
        rw [if_neg early,if_neg early,eq.sweep (k.sweep lost skip early)]
      constructor
      · simp only [retireSlot,la,lb,Option.any_some,k.lost]
      · simp only [slotTrace,la,lb,inspect,first,← k.lost]
        by_cases lost : clearSlot a.input.x x = true
        · simp only [if_pos lost,last lost]
        · simp only [if_neg lost]

end matching


end Quic.DetectLoss.Machine.RISCV64
