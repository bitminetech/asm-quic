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
import Proofs.QuicDetectLossRISCV64SlotVisible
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

variable {m n : Nat} {u v : RAMMachine}

theorem RetireStart.publicInput (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (h : RetireStart a s i item) (lost : retireSlot a.input.x item = true)
    {c : RecordGone.RISCV64.Invocation} (ctx : RetireContext a d s c) :
    AtRetirement .linuxRV a.input i (RecordGone.RISCV64.bytes c c.initial) (RecordGone.RISCV64.buffers c) := by
    unfold RecordGone.RISCV64.bytes
    rw [ctx.storage,ctx.initial,ctx.physical]
    refine ⟨?_,h.progress,item,h.atSlot,lost,(h.requestBytes e valid d).1⟩
    have bound := bound_calls e d
    unfold retireBuffers retirementLayout
    rw [bound.dest,bound.ret] <;> rfl

namespace matching
variable (eq : matching a b) (e : Loaded l a) (f : Loaded l' b)
  (va : a.input.x.space ≤ 2) (vb : b.input.x.space ≤ 2)
  (ha : a.input.x.largestAcked = some m) (hb : b.input.x.largestAcked = some n)
include eq e f va vb ha hb

theorem round {x y'} (left : ScanRound a z.retirement m i s x t)
    (right : ScanRound b y.retirement n i u y' v) :
    ∃ j k, a.input.x.occupied[i]? = some j ∧ b.input.x.occupied[i]? = some k ∧
      slotLog a m i j x = slotLog b n i k y' := by
  cases left with
  | keep pa kept =>
    cases right with
    | keep pb other =>
      have pair := eq.slot va vb ha hb pa pb
      exact ⟨_,_,pa,pb,by simp only [slotLog,eq.layout,eq.conn,eq.record,pair.2]⟩
    | remove pb lost =>
      have pair := (eq.slot va vb ha hb pa pb).1
      simp [kept,lost] at pair
  | remove pa lost _ _ _ _ _ child _ _ _ witness =>
    cases right with
    | keep pb other =>
      have pair := (eq.slot va vb ha hb pa pb).1
      simp [lost,other] at pair
    | remove pb dropped _ _ _ _ _ child' _ _ _ witness' =>
      obtain ⟨c,ctx,_,done⟩ := witness
      obtain ⟨c',ctx',_,done'⟩ := witness'
      have trace := done.sameTrace done' (Agrees.retire eq (child.publicInput e va lost ctx)
        (child'.publicInput f vb dropped ctx'))
      have pair := eq.slot va vb ha hb pa pb
      exact ⟨_,_,pa,pb,by simp only [slotLog,eq.layout,eq.conn,eq.record,pair.2,trace]⟩

theorem rounds {xs ys} (left : ScanRounds a z.retirement m i s xs t)
    (right : ScanRounds b y.retirement n i u ys v) (len : xs.length = ys.length) :
    allSlots a m i xs = allSlots b n i ys := by
  induction left generalizing u ys with
  | stop =>
    have nil : ys = [] := List.length_eq_zero_iff.mp len.symm
    rw [nil,allSlots,allSlots]
  | step first rest ih =>
    cases right with
    | stop => simp at len
    | step head tail =>
      obtain ⟨j,k,pa,pb,trace⟩ := eq.round e f va vb ha hb first head
      have next := ih tail (Nat.succ.inj len)
      rw [allSlots,allSlots,pa,pb]
      simp only [trace,next]

end matching


end Quic.DetectLoss.Machine.RISCV64
