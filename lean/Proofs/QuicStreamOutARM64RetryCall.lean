import Proofs.QuicStreamOutRetryNext
import Proofs.QuicStreamOutARM64ThroughFinish
import Proofs.QuicStreamOutARM64SelectLoss
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64ThroughDelete

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {layout : WriterMap os.profile} {d : Invocation os}

abbrev RetryLog := Sum RemoveLog WriterLog

def retryChildren (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) :=
  removeChildren a (writerChild a layout ring)

def retryCost (p : Profile) : RetryLog → Nat := removeCharge (writerCost p)

def retryLift (xs : List (Observation WriterLog)) : List (Observation RetryLog) :=
  xs.map (relabel Sum.inr)

theorem retryLiftCost (p : Profile) (xs : List (Observation WriterLog)) :
    cost (retryCost p) (retryLift xs) = cost (writerCost p) xs :=
  costRelabel _ _ _ (fun _ => rfl) _

theorem retryLiftRoute {t : Arm64.State} {xs : List (Observation WriterLog)}
    (run : Route engine os.profile a.b (writerChild a layout ring) xs s t) :
    Route engine os.profile a.b (retryChildren a layout ring) (retryLift xs) s t := by
  have only := run.only (fun k => k = .frame) (fun _ _ _ h => h.1)
  exact run.liftCalls (d := retryChildren a layout ring) Sum.inr only (by rintro _ rfl _ _;rfl) (by rintro _ rfl _ _ _ h;exact h)

def lossRequest (p : Profile) (b : Buffers) (kind : Reply) (log : WriterLog) : List (Observation RetryLog) :=
  ((lossCountLog b).map Observation.step ++ (selectLossLog b).map Observation.step) ++
    retryLift (attemptLog p b .lost kind log)

theorem tryLoss (e : Loaded l a) (img : WriterImage a layout ring)
    (src : DataAt a s 828 q) (valid : ValidLoss a.b q) (pending : q.losses.count ≠ 0) :
    let result := frameResult a.b (bytes a.initial.mem) q (lossJob q)
    ∃ t log, Route engine os.profile a.b (retryChildren a layout ring)
        (lossRequest os.profile a.b (reply result) log) s t ∧
      WriterObserved a layout ring q (lossJob q) log ∧
      cost (retryCost os.profile) (lossRequest os.profile a.b (reply result) log) ≤
        24*a.b.q.arena + 8*a.b.q.queue.written + 650 ∧
      Returned a q (lossJob q) .lost result t := by
  intro result
  obtain ⟨u,head,test⟩ := testLoss e src
  rw [if_neg pending] at test
  obtain ⟨v,m,choose,selected,data⟩ := selectLoss e test valid pending
  obtain ⟨t,log,run,seen,bound,back⟩ := throughAttempt e img selected data (valid.bound pending).2
  refine ⟨t,log,.append (.append (.block head (lossCountScope e)) (.block choose (selectLossScope e)))
    (retryLiftRoute run),seen,?_,back⟩
  rw [lossRequest,costAppend,costAppend,costSteps,costSteps,retryLiftCost]
  have headLen : (lossCountLog a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have selectLen : (selectLossLog a.b).length ≤ 10 := Nat.le_of_ble_eq_true rfl
  have limit := Nat.le_trans (valid.bound pending).1 e.geometry.sent
  unfold result
  omega

noncomputable def lossAdvance (p : Profile) (b : Buffers) (q : Quic.StreamOut.State)
    (count : Nat) : List (Observation RetryLog) :=
  (advanceLossLog b).map Observation.step ++
    if count < (lossJob q).count then [] else deletePath WriterLog p b q.losses.count

theorem afterLoss (e : Loaded l a) (z : RemoveImage a) (layout : WriterMap os.profile) (ring : Load os.profile)
    (prior : Prior a.b.q q) (valid : ValidLoss a.b q) (pending : q.losses.count ≠ 0)
    (src : Returned a q (lossJob q) .lost ans s)
    (eq : frameResult a.b (bytes a.initial.mem) q (lossJob q) = ans) (sent : reply ans = .sent) :
    ∃ t, Route engine os.profile a.b (retryChildren a layout ring)
        (lossAdvance os.profile a.b q ans.report.1) s t ∧
      cost (retryCost os.profile) (lossAdvance os.profile a.b q ans.report.1) ≤ 64 ∧
      DataAt a t 828 (resumed a.b q ans) := by
  obtain ⟨u,path,next⟩ := advanceLoss e prior.toWithin valid pending src eq sent
  have bound := advanceLossLength a.b
  have run := Route.block (c := retryChildren a layout ring) path (advanceLossScope e)
  rw [resumed_eq,lossAdvance]
  by_cases short : ans.report.1 < (lossJob q).count
  · rw [if_pos short] at next
    rw [if_pos short,if_pos short,List.append_nil]
    exact ⟨u,run,by rw [costSteps];omega,next⟩
  · rw [if_neg short] at next
    rw [if_neg short,if_neg short]
    obtain ⟨t,tail,deleted⟩ := throughDelete e z (writerChild a layout ring) next (Nat.pos_of_ne_zero pending) valid.1
    refine ⟨t,run.append tail,?_,deleted⟩
    rw [costAppend,costSteps]
    exact Nat.add_le_add bound (deleteCost (writerCost os.profile) os.profile a.b (Nat.pos_of_ne_zero pending) valid.1)

end Quic.StreamOut.ARM64
