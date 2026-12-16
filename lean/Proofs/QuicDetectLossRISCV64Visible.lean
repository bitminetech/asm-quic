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
import Proofs.QuicDetectLossRISCV64Complete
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

def matching (a b : Invocation) := Agrees .linuxRV a.input b.input

namespace matching

variable (eq : matching a b)
include eq

theorem layout : buffers a = buffers b := Agrees.layout eq

theorem conn : connection a = connection b := by
  have word : connWord (bytes a a.initial) (buffers a) = connWord (bytes b b.initial) (buffers b) :=
    BitVec.eq_of_toNat_eq (a.input.conn_nat.trans ((Agrees.conn eq).trans b.input.conn_nat.symm))
  unfold connection ptrConn
  rw [word,eq.layout]

theorem ptr : spacePtr a = spacePtr b := by
  have sp : (space a).toNat = (space b).toNat :=
    a.input.space_nat.trans ((Agrees.space eq).trans b.input.space_nat.symm)
  unfold spacePtr spaceResult
  rw [eq.conn,sp]

theorem start : pnLog a = pnLog b := by
  simp only [pnLog,pnTrace,pnKey,eq.layout]

theorem record : recordTrace a = recordTrace b := by
  simp only [recordTrace,recordKey,eq.conn,eq.layout]

theorem timer : afterSpace a = afterSpace b := by
  simp only [afterSpace,eq.ptr,eq.layout]

theorem timing : timingTrace a = timingTrace b := by
  have h := Agrees.timing eq
  simp only [timingTrace,eq.layout,eq.conn,maximumTrace,h.smooth,h.overflow,
    floorTrace,h.floor,cutoffTrace,h.clock]

theorem ring : toRing a = toRing b := by
  simp only [toRing,eq.timer,eq.timing,eq.layout,eq.conn]

theorem stage : toScan a = toScan b := by
  simp only [toScan,eq.ring,eq.conn,trailerPtr,Agrees.trailer eq,eq.layout]

theorem historyRows {u v : Nat} {rs ss : List HistoryEntry} (h : PairRows u v rs ss) :
    rs.length = ss.length ∧ rowSweepTrace a u rs = rowSweepTrace b v ss := by
  induction h with
  | nil => simp only [rowSweepTrace,eq.layout,and_self,eq_self_iff_true]
  | stop left right remaining =>
    simp only [rowSweepTrace,rowPtr,historyPtr,eq.layout,Agrees.base eq,Agrees.size eq,
      List.length_cons,remaining,if_pos left,if_pos right,and_self,eq_self_iff_true]
  | step left right ack tail ih =>
    simp only [rowSweepTrace,rowPtr,historyPtr,eq.layout,Agrees.base eq,Agrees.size eq,
      List.length_cons,ih.1,if_neg left,if_neg right,ack,ih.2,and_self,eq_self_iff_true]

theorem sweep {q r : List HistoryEntry × Option SpanSweep} {u v : Nat} (h : SweepAgrees q r u v) :
    sweepTrace a q u = sweepTrace b r v := by
  have best := h.best
  unfold keepsBest at best
  simp only [sweepTrace,eq.layout,(eq.historyRows h.rows).2,chooseTrace,h.first,h.clean,h.same,
    finishSpanTrace,widthW,best] <;> rfl

end matching


end Quic.DetectLoss.Machine.RISCV64
