import Proofs.QuicRecordSentRISCV64Account

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def wholeTrace (a : Invocation) (es : List PTOPeriod.Event) :=
  (accountTrace a ++ (if a.x.eliciting then recoveryTrace a es else [])) ++
    (finalLog a.b).map Observation.step

def plan (a : Invocation) (log : List Observation) :=
  ∃ es, (a.x.eliciting → TimerPlan a es) ∧ log = wholeTrace a es

theorem sameInitial {b : Invocation} (ptr : a.b = b.b) (pub : Public a.x b.x) :
    accountTrace a = accountTrace b := by
  have key : payload a = payload b := by
    simp only [payload,Buffers.copyBuffers,Buffers.slot,ptr,pub.record,Input.refBytes,pub.count]
  have ring : ringTrace a.b a.x = ringTrace b.b b.x := by
    simp only [ringTrace,Buffers.recordBuffers,Buffers.conn,ptr,pub.conn]
  rw [ptr] at ring
  simp only [accountTrace,initialTrace,ring,copyEvents,key,pub.flight,
    reserveSlotLog,numberSlotLog,stampSlotLog,packSlotLog,chargeLog,
    Buffers.slot,Buffers.conn,pub.conn,pub.record,ptr]

theorem paired {b : Invocation} {xs ys : List Observation} (p : plan a xs) (q : plan b ys)
    (ptr : a.b = b.b) (pub : Public a.x b.x) : xs = ys := by
  obtain ⟨es,left,rfl⟩ := p
  obtain ⟨fs,right,rfl⟩ := q
  rw [wholeTrace,wholeTrace,sameInitial ptr pub,← pub.eliciting]
  by_cases yes : a.x.eliciting
  · have same := timer_same (coverage_checked) (left yes) (right (pub.eliciting ▸ yes)) ptr pub yes
    simp only [if_pos yes,recoveryTrace,incSpaceLog,timeSpaceLog,Buffers.selected,
      pub.space yes,ptr,same]
  · rw [if_neg yes,if_neg yes,ptr]

theorem budget (a : Invocation) (es : List PTOPeriod.Event)
    (copied : (copyEvents a).length ≤ 7 * a.x.refBytes + 9) (timer : es.length ≤ 390) :
    cost (wholeTrace a es) ≤ fuel a.x := by
  have ring : (ringTrace a.b a.x).length ≤ 20 := by exact of_decide_eq_true rfl
  have space : (spaceTrace a.b).length ≤ 12 := by exact of_decide_eq_true rfl
  have lentry : (entryLog a.b).length = 24 := rfl
  have lloadSlot : (loadSlotLog a.b).length = 2 := rfl
  have lreserveSlot : (reserveSlotLog a.b a.x).length = 5 := rfl
  have lnumberSlot : (numberSlotLog a.b a.x).length = 2 := rfl
  have lstampSlot : (stampSlotLog a.b a.x).length = 2 := rfl
  have lpackSlot : (packSlotLog a.b a.x).length = 12 := rfl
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
  have lcharge : (chargeLog a.b a.x).length = 6 := rfl
  have lfinal : (finalLog a.b).length = 16 := rfl
  unfold wholeTrace accountTrace
  by_cases f : a.x.inFlight <;> by_cases y : a.x.eliciting <;>
    simp only [f,y,if_true,if_false,Bool.false_eq_true,initialTrace,recoveryTrace,cost_append,
      cost_steps,cost_one,Observation.cost,cost_nil,fuel,
      lentry, lloadSlot, lreserveSlot, lnumberSlot, lstampSlot, lpackSlot, lcopySetup, lcopyCall, lflight, lspaceSetup, lspace, lselectSpace, lincSpace, ltimeSpace, ltimerSetup, ltimer, lelicit, lcharge, lfinal] <;> omega

end Quic.RecordSent.RISCV64
