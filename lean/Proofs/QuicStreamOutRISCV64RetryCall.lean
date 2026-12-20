import Proofs.QuicStreamOutRetryNext
import Proofs.QuicStreamOutRISCV64ThroughFinish
import Proofs.QuicStreamOutRISCV64SelectLoss
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64ThroughDelete

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

variable {layout : WriterMap .linuxRV} {d : Invocation}

abbrev RetryLog := Sum RemoveLog WriterLog

def retryChildren (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV) :=
  removeChildren a (writerChild a layout ring)

def retryCost (p : Profile) : RetryLog → Nat := removeCharge (writerCost p)

def retryLift (xs : List (Observation WriterLog)) : List (Observation RetryLog) :=
  xs.map (relabel Sum.inr)

theorem retryLiftCost (p : Profile) (xs : List (Observation WriterLog)) :
    cost (retryCost p) (retryLift xs) = cost (writerCost p) xs :=
  costRelabel _ _ _ (fun _ => rfl) _

theorem retryLiftRoute {t : RAMMachine} {xs : List (Observation WriterLog)}
    (run : Route engine .linuxRV a.b (writerChild a layout ring) xs s t) :
    Route engine .linuxRV a.b (retryChildren a layout ring) (retryLift xs) s t := by
  have only := run.only (fun k => k = .frame) (fun _ _ _ h => h.1)
  exact run.liftCalls (d := retryChildren a layout ring) Sum.inr only (by rintro _ rfl _ _;rfl) (by rintro _ rfl _ _ _ h;exact h)

def lossRequest (b : Buffers) (kind : Reply) (log : WriterLog) : List (Observation RetryLog) :=
  ((lossCountLog b).map Observation.step ++ (selectLossLog b).map Observation.step) ++
    retryLift (attemptLog b .lost kind log)

theorem tryLoss (e : Loaded l a) (img : WriterImage a layout ring)
    (src : DataAt l a s 654 q) (valid : ValidLoss a.b q) (pending : q.losses.count ≠ 0) :
    let result := frameResult a.b (bytes a a.initial) q (lossJob q)
    ∃ t log, Route engine .linuxRV a.b (retryChildren a layout ring)
        (lossRequest a.b (reply result) log) s t ∧
      WriterObserved a layout ring q (lossJob q) log ∧
      cost (retryCost .linuxRV) (lossRequest a.b (reply result) log) ≤
        24*a.b.q.arena + 8*a.b.q.queue.written + 650 ∧
      Returned l a q (lossJob q) .lost result t := by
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

noncomputable def lossAdvance (a : Invocation) (q : Quic.StreamOut.State)
    (count : Nat) : List (Observation RetryLog) :=
  (advanceLossLog a.b).map Observation.step ++
    if count < (lossJob q).count then [] else deletePath WriterLog a q.losses.count

theorem afterLoss (e : Loaded l a) (z : RemoveImage a) (layout : WriterMap .linuxRV) (ring : Load .linuxRV)
    (prior : Prior a.b.q q) (valid : ValidLoss a.b q) (pending : q.losses.count ≠ 0)
    (src : Returned l a q (lossJob q) .lost ans s)
    (eq : frameResult a.b (bytes a a.initial) q (lossJob q) = ans) (sent : reply ans = .sent) :
    ∃ t, Route engine .linuxRV a.b (retryChildren a layout ring)
        (lossAdvance a q ans.report.1) s t ∧
      cost (retryCost .linuxRV) (lossAdvance a q ans.report.1) ≤ 64 ∧
      DataAt l a t 654 (resumed a.b q ans) := by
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
    exact Nat.add_le_add bound (deleteCost (writerCost .linuxRV) a (Nat.pos_of_ne_zero pending) valid.1)

end Quic.StreamOut.RISCV64
