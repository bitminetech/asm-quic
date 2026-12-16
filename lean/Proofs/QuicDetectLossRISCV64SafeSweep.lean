import Expected.QuicDetectLossRISCV64Checked
import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SafeSelect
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

theorem future_length (xs : List HistoryEntry) (now : Nat) :
    (future xs now).length ≤ xs.length := by
  have split : xs.takeWhile (fun r => decide (r.timeSent < now)) ++ future xs now = xs :=
    List.takeWhile_append_dropWhile
  have eq := congrArg List.length split
  rw [List.length_append] at eq
  omega

def rowsLeft (x : Expected.Input) (i : Nat) := (prefixCursor x i).1.length

def rowsUsed (x : Expected.Input) (i : Nat) := rowsLeft x i - rowsLeft x (i+1)

theorem rows_left_le (x : Expected.Input) (atSlot : x.occupied[i]? = some item) :
    rowsLeft x (i+1) ≤ rowsLeft x i := by
  unfold rowsLeft
  by_cases lost : ∃ pkt, item.live = some pkt ∧ clearSlot x pkt = true
  · obtain ⟨pkt,live,lost⟩ := lost
    rw [(prefix_lost x i item pkt atSlot live lost).2.2.2]
    split
    · rw [cursor_next]
      exact future_length _ _
    · exact Nat.le_refl _
  · rw [(prefix_no_loss x i item atSlot (by
      intro pkt live
      exact Bool.eq_false_iff.mpr (fun yes => lost ⟨pkt,live,yes⟩))).2]
    exact Nat.le_refl _

theorem check_rows (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (atSlot : a.input.x.occupied[i]? = some item) (now : Nat) (tail : TailRows a.input.x rows) :
    Fits .linuxRV (buffers a) (rowSweepTrace a now rows)
      (8 + 20 * (rows.length - (future rows now).length)) := by
  induction rows with
  | nil => exact (check_rowTestTrace e).raise (by omega)
  | cons r rs ih =>
    have step := (check_rowTestTrace e).cat
      ((check_rowReadTrace e valid atSlot tail).cat (check_rowCompareTrace e))
    rw [rowSweepTrace]
    by_cases stop : now ≤ r.timeSent
    · rw [if_pos stop,List.append_nil]
      exact step.raise (by omega)
    · have lt := Nat.lt_of_not_ge stop
      rw [if_neg stop]
      have next := (check_rowAckTrace e valid atSlot tail).cat
        ((check_rowAdvanceTrace e).cat (ih tail.tail))
      have le : (future rs now).length ≤ rs.length := future_length _ _
      have eq : future (r :: rs) now = future rs now := by
        simp only [future,List.dropWhile_cons,decide_eq_true_eq,if_pos lt]
      rw [eq,List.length_cons]
      exact ((check_rowTestTrace e).cat ((check_rowReadTrace e valid atSlot tail).cat
        ((check_rowCompareTrace e).cat next))).raise (by omega)

theorem check_sweep (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (atSlot : a.input.x.occupied[i]? = some item) (now : Nat) :
    let q := prefixCursor a.input.x i
    Fits .linuxRV (buffers a) (sweepTrace a q now)
      (64 + 20 * (q.1.length - (future q.1 now).length)) := by
  intro q
  let mark := crossed q.1 now
  have parts := (check_rowStartTrace e).cat
    ((check_rows e valid atSlot now (prefix_tail a.input.x i)).cat
      ((check_saveRowsTrace e).cat ((check_chooseTrace e q.2 (BitVec.ofNat 64 mark)).cat
        ((check_saveEndpointsTrace e).cat (check_finishSpanTrace e (stagedSpan q.2 mark now))))))
  exact parts.raise (by unfold q;omega)

theorem check_lost (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (atSlot : a.input.x.occupied[i]? = some item) {pkt : Packet}
    (live : item.live = some pkt) (lost : clearSlot a.input.x pkt = true) :
    Fits .linuxRV (buffers a) (lostTrace a i item pkt) (96 + 20 * rowsUsed a.input.x i) := by
  have flags := check_lossFlagsTrace e i item pkt
  have test := check_sampleCheckTrace e
  unfold lostTrace
  by_cases quiet : pkt.ackEliciting = false
  · rw [if_pos quiet,List.append_nil]
    exact flags.raise (by omega)
  rw [if_neg quiet]
  by_cases early : a.input.x.firstRTT.any (· < pkt.timeSent) = false
  · rw [if_pos early,List.append_nil]
    exact (flags.cat test).raise (by omega)
  have ack : pkt.ackEliciting = true := by simpa using quiet
  have later : a.input.x.firstRTT.any (· < pkt.timeSent) = true := by simpa using early
  have next := (prefix_lost a.input.x i item pkt atSlot live lost).2.2.2
  simp only [ack,later,Bool.true_and,if_true,cursor_next] at next
  rw [if_neg early,rowsUsed,rowsLeft,rowsLeft,next]
  exact (flags.cat (test.cat (check_sweep e valid atSlot pkt.timeSent))).raise (by dsimp only;omega)

theorem check_slot (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (atSlot : a.input.x.occupied[i]? = some item) (ack : Nat) :
    Fits .linuxRV (buffers a) (slotTrace a i item ack) (160 + 20 * rowsUsed a.input.x i) := by
  have beginScan := check_inspectTrace e valid atSlot
  unfold slotTrace
  cases live : item.live with
  | none => rw [List.append_nil];exact beginScan.raise (by omega)
  | some pkt =>
    have select := check_liveSlotTrace e valid atSlot ack pkt
    dsimp only
    split
    · rename_i lost
      exact (beginScan.cat (select.cat (check_lost e valid atSlot live lost))).raise (by omega)
    · rw [List.append_nil]
      exact (beginScan.cat select).raise (by omega)

end Quic.DetectLoss.Machine.RISCV64
