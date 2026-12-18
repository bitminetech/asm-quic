import Proofs.QuicRecordSentARM64Account

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


def wholeTrace (a : Invocation os) (es : List (Address × List (Address × Nat) × List (Address × Nat))) :=
  (accountTrace a ++ (if a.x.eliciting then recoveryTrace a es else [])) ++
    (finalLog a.b).map Observation.step

def plan (a : Invocation os) (log : List Observation) :=
  ∃ es, (a.x.eliciting → TimerPlan a es) ∧ log = wholeTrace a es

theorem sameInitial {b : Invocation os} (ptr : a.b = b.b) (pub : Public a.x b.x) :
    accountTrace a = accountTrace b := by
  have key : payload a = payload b := by
    simp only [payload,Buffers.copyBuffers,Buffers.slot,ptr,pub.record,Input.refBytes,pub.count]
  have ring : ringTrace a.b a.x os = ringTrace b.b b.x os := by
    simp only [ringTrace,Buffers.recordBuffers,Buffers.conn,ptr,pub.conn]
  rw [ptr] at ring
  simp only [accountTrace,initialTrace,ring,copyEvents,key,pub.flight,
    reserveSlotLog,numberSlotLog,stampSlotLog,packSlotLog,chargeLog,
    Buffers.slot,Buffers.conn,pub.conn,pub.record,ptr]

theorem paired {b : Invocation os} {xs ys : List Observation} (p : plan a xs) (q : plan b ys)
    (ptr : a.b = b.b) (pub : Public a.x b.x) : xs = ys := by
  obtain ⟨es,left,rfl⟩ := p
  obtain ⟨fs,right,rfl⟩ := q
  rw [wholeTrace,wholeTrace,sameInitial ptr pub,← pub.eliciting]
  by_cases yes : a.x.eliciting
  · have same := timer_same (coverage_checked os) (left yes) (right (pub.eliciting ▸ yes)) ptr pub yes
    simp only [if_pos yes,recoveryTrace,incSpaceLog,timeSpaceLog,Buffers.selected,
      pub.space yes,ptr,same]
  · rw [if_neg yes,if_neg yes,ptr]

theorem budget (a : Invocation os) (es : List (Address × List (Address × Nat) × List (Address × Nat)))
    (copied : (copyEvents a).length ≤ 7 * a.x.refBytes + 9) (timer : es.length ≤ 365) :
    cost (wholeTrace a es) ≤ fuel a.x := by
  have ring : (ringTrace a.b a.x os).length ≤ 20 := by cases os <;> exact of_decide_eq_true rfl
  have space : (spaceTrace a.b os).length ≤ 12 := by cases os <;> exact of_decide_eq_true rfl
  have lentry : (entryLog a.b).length = 13 := rfl
  have lloadSlot : (loadSlotLog a.b).length = 2 := rfl
  have lreserveSlot : (reserveSlotLog a.b a.x).length = 3 := rfl
  have lnumberSlot : (numberSlotLog a.b a.x).length = 2 := rfl
  have lstampSlot : (stampSlotLog a.b a.x).length = 2 := rfl
  have lpackSlot : (packSlotLog a.b a.x).length = 9 := rfl
  have lcopySetup : (copySetupLog a.b).length = 5 := rfl
  have lcopyCall : (copyCallLog a.b).length = 1 := rfl
  have lflight : (flightLog a.b).length = 2 := rfl
  have lspaceSetup : (spaceSetupLog a.b).length = 2 := rfl
  have lspace : (spaceLog a.b).length = 1 := rfl
  have lselectSpace : (selectSpaceLog a.b).length = 2 := rfl
  have lincSpace : (incSpaceLog a.b a.x).length = 3 := rfl
  have ltimeSpace : (timeSpaceLog a.b a.x).length = 2 := rfl
  have ltimerSetup : (timerSetupLog a.b).length = 2 := rfl
  have ltimer : (timerLog a.b).length = 1 := rfl
  have lelicit : (elicitLog a.b).length = 2 := rfl
  have lcharge : (chargeLog a.b a.x).length = 4 := rfl
  have lfinal : (finalLog a.b).length = 6 := rfl
  unfold wholeTrace accountTrace
  by_cases f : a.x.inFlight <;> by_cases y : a.x.eliciting <;>
    simp only [f,y,if_true,if_false,Bool.false_eq_true,initialTrace,recoveryTrace,cost_append,
      cost_steps,cost_one,Observation.cost,cost_nil,fuel,
      lentry, lloadSlot, lreserveSlot, lnumberSlot, lstampSlot, lpackSlot, lcopySetup, lcopyCall, lflight, lspaceSetup, lspace, lselectSpace, lincSpace, ltimeSpace, ltimerSetup, ltimer, lelicit, lcharge, lfinal] <;> omega

end Quic.RecordSent.ARM64
