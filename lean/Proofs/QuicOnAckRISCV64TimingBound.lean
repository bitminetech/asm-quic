import Proofs.QuicOnAckRISCV64SamplePath

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v w : Address}


variable {b : Buffers} {choice : Timing} {es fs : SampleLog}

def sampleCharge {α : Type} (charge : α → Nat) :=
  sentCharge (Sum.elim (List.length (α := RTTSample.TraceEvent)) charge)

theorem TimingSeen.equal {n : Bytes}
    (left : TimingSeen b m v choice es) (right : TimingSeen b n v choice fs)
    (key : ∀ d, choice = .sample d → sampleInput b m d v = sampleInput b n d v) :
    es = fs := by
  cases choice with
  | sample d =>
    have eq := key d rfl
    have shown := left.1
    rw [eq] at shown
    exact shown.equal right.1
  | _ => exact Eq.trans left (Eq.symm right)

theorem timingBound {α : Type} (charge : α → Nat) (a : Invocation) (q : Request)
    (seen : TimingSeen a.b m v choice es) :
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

end Quic.OnAck.RISCV64
