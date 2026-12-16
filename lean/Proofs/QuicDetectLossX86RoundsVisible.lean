import Expected.QuicDetectLossPublic
import Expected.QuicDetectLossX86Checked
import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SlotVisible
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {off : Nat}

variable {z : Deployment l a}

open Quic.HeapFree.Registered (Access)
variable {i : Nat} {item : Expected.Slot} {rows : List HistoryEntry} {row : HistoryEntry}


variable {b : Invocation os} {l' : Load os.profile} {y : Deployment l' b}

variable {m n : Nat} {u v : Cpu}

theorem RetireStart.publicInput (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (h : RetireStart a s i item) (lost : retireSlot a.input.x item = true)
    {c : RecordGone.X86_64.Invocation os} (ctx : RetireContext a d s c) :
    AtRetirement os.profile a.input i (bytes c.initial.mem) (RecordGone.X86_64.buffers c) := by
    rw [ctx.storage,ctx.initial]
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


end Quic.DetectLoss.Machine.X86_64
