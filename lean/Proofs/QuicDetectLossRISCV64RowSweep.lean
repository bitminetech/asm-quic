import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RowAdvance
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


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

def rowSweepTrace (a : Invocation) (endTime : Nat) : List HistoryEntry → List Event
  | [] => rowTestTrace (buffers a)
  | row :: rows =>
    let p := buffers a
    let ptr := rowPtr p a.input.ring a.input.x (row :: rows)
    rowTestTrace p ++ (rowReadTrace p ptr ++ (rowCompareTrace p ++
      if endTime ≤ row.timeSent then [] else
        rowAckTrace p ptr row.acknowledged ++ (rowAdvanceTrace p ++ rowSweepTrace a endTime rows)))

theorem rowSweep_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    {pkt : Packet} (live : item.live = some pkt) (seed : Nat)
    (h : RowScan a s i item 354 q rows (BitVec.ofNat 64 seed)) :
    ∃ t, Steps (buffers a).entry (rowSweepTrace a pkt.timeSent rows) s t ∧
      RowScan a t i item 386 q (rows.dropWhile (fun r => decide (r.timeSent < pkt.timeSent)))
        (BitVec.ofNat 64 (scanNewestAck (rows.takeWhile (fun r => decide (r.timeSent < pkt.timeSent))) seed)) := by
  induction rows generalizing s seed with
  | nil =>
    obtain ⟨t,run,ht⟩ := rowTest_run e valid h
    rw [if_pos rfl] at ht
    exact ⟨t,run,ht⟩
  | cons row rows ih =>
    obtain ⟨u,test,hu⟩ := rowTest_run e valid h
    rw [if_neg (List.cons_ne_nil _ _)] at hu
    obtain ⟨v,read,hv,stamp⟩ := rowRead_run e valid store hu
    obtain ⟨w,cmp,hw,time⟩ := rowCompare_run e valid live hv stamp
    rw [rowSweepTrace]
    by_cases stop : pkt.timeSent ≤ row.timeSent
    · rw [if_pos stop] at hw
      simp only [if_pos stop,List.append_nil,List.takeWhile_cons,List.dropWhile_cons,
        decide_eq_true_eq,if_neg (Nat.not_lt.mpr stop)]
      exact ⟨w,test.append (read.append cmp),hw⟩
    rw [if_neg stop] at hw
    have before := Nat.lt_of_not_ge stop
    obtain ⟨y,ack,hy⟩ := rowAck_run e valid store hw time
    obtain ⟨z,step,hz⟩ := rowAdvance_run e hy
    let next := if row.acknowledged then row.timeSent else seed
    have eq : (if row.acknowledged then rowTime row else BitVec.ofNat 64 seed) = BitVec.ofNat 64 next := by
      unfold next rowTime
      cases row.acknowledged <;> rfl
    rw [eq] at hz
    obtain ⟨t,rest,ht⟩ := ih next hz
    simp only [if_neg stop,List.takeWhile_cons,List.dropWhile_cons,decide_eq_true_eq,if_pos before]
    exact ⟨t,test.append (read.append (cmp.append (ack.append (step.append rest)))),ht⟩

end Quic.DetectLoss.Machine.RISCV64
