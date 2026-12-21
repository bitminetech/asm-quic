import Proofs.QuicOnAckX86SamplePath

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v w : Address}


variable {b : Buffers} {choice : Timing} {es fs : SampleLog}

def sampleCharge {α : Type} (charge : α → Nat) :=
  sentCharge (Sum.elim (List.length (α := RTTSample.TraceEvent)) charge)

theorem TimingSeen.equal {n : Bytes}
    (left : TimingSeen os b m v choice es) (right : TimingSeen os b n v choice fs)
    (key : ∀ d, choice = .sample d → sampleInput b m d v = sampleInput b n d v) :
    es = fs := by
  cases choice with
  | sample d =>
    have eq := key d rfl
    have shown := left.1
    rw [eq] at shown
    exact shown.equal right.1
  | _ => exact Eq.trans left (Eq.symm right)

theorem timingBound {α : Type} (charge : α → Nat) (a : Invocation os) (q : Request)
    (seen : TimingSeen os a.b m v choice es) :
    cost (sampleCharge charge) (timingTrace α a q choice es) ≤ 84 := by
  have call : cost (sampleCharge charge) (sampleRoute α a es) = 1 + es.length := by
    change 1 + (es.length + 0) = _
    rfl
  have bound : es.length ≤ 56 := by
    cases choice <;> simp only [TimingSeen] at seen
    all_goals first | exact seen.2 | (rw [seen];decide)
  have delay : (delayLog a q).length ≤ 4 := by
    unfold delayLog;split <;> simp [delayBranchLog,includeDelayLog]
  cases choice <;> simp only [timingTrace,costAppend,costSteps,call,anyEvidenceLog,sampleGateLog,
    clockCheckLog,orderedCheckLog,placeLatestLog,prepareSampleLog,List.length_cons,List.length_nil,
    List.append_nil] <;> omega

end Quic.OnAck.X86_64
