import Expected.QuicRecordSentMachine
import Proofs.QuicRecordSentTimerEffect
import Proofs.QuicRecordSentRISCV64TimerControl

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


open Quic.SetLossTimer (lossTimerOffset)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
variable {h : TimerReady a s} {e : Loaded load a} {es : List PTOPeriod.Event}


def TimerPlan (a : Invocation) (es : List PTOPeriod.Event) : Prop :=
  ∃ (load : Load .linuxRV) (s t : RAMMachine) (h : TimerReady a s) (e : Loaded load a),
    TimerResult h e es t

theorem timer_same {b : Invocation} {fs : List PTOPeriod.Event}
    (cov : coverage) (left : TimerPlan a es) (right : TimerPlan b fs)
    (ptr : a.b = b.b) (pub : Public a.x b.x) (yes : a.x.eliciting) : es = fs := by
  obtain ⟨_,s,t,h,e,r⟩ := left
  obtain ⟨_,u,v,k,d,z⟩ := right
  have schedule : SetLossTimer.RFC9002.Registered.PublicSchedule (SetLossTimer.RFC9002.RISCV64.registered .linux) :=
    cov.2.2.2.publicControlAndAddresses
  refine schedule (timerCall h e) (timerCall k d) (h.enter_timer e) (k.enter_timer d) ?_
    es fs r.witness.plan z.witness.plan
  have config := (h.config e).trans ((pub.timer yes).trans (k.config d).symm)
  have base : a.calls.timer.base = b.calls.timer.base := by
    rw [← e.located.timer,← d.located.timer,ptr]
  have conn : a.b.conn a.x = b.b.conn b.x := by rw [Buffers.conn,Buffers.conn,ptr,pub.conn]

  exact ⟨config,base,congrArg (fun x : Buffers => x.childSP .linuxRV) ptr,conn,
    congrArg (fun x : Buffers => x.state + 208) ptr⟩

end Quic.RecordSent.RISCV64
