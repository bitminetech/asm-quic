import Expected.QuicStreamOutRISCV64Images
import Proofs.QuicStreamOutControlSame
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64ThroughLoss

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

variable {layout : WriterMap .linuxRV} {d : Invocation} {q' : Quic.StreamOut.State}


abbrev Log := ControlLog (IndexedLog RetryLog)

def embedRetry (x : RetryLog) : Log := injectIndex (.inr x)

def chargeLog (p : Profile) : Log → Nat := prefixCharge (retryCost p)

theorem embedRoute (img : Images a layout ring) {t : RAMMachine} {xs : List (Observation RetryLog)}
    (run : Route engine .linuxRV a.b (retryChildren a layout ring) xs s t) :
    Route engine .linuxRV a.b (children img) (xs.map (relabel embedRetry)) s t := by
  have only : OnlyCalls (fun k => k = .remove ∨ k = .frame) xs := by
    apply run.only
    intro k v w h
    cases k <;> first | exact .inl rfl | exact .inr h.1
  exact run.liftCalls (d := children img) embedRetry only
    (by rintro _ (rfl|rfl) _ _ <;> rfl) (by rintro _ (rfl|rfl) _ _ _ h <;> exact h)

inductive DataObserved (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV)
    (q : Quic.StreamOut.State) : List (Observation Log) → Prop where
  | reset (stop : q.has 2048 = true) : DataObserved a layout ring q []
  | retry {xs : List (Observation RetryLog)} (go : q.has 2048 ≠ true)
      (seen : RetryObserved a layout ring q xs) :
      DataObserved a layout ring q (xs.map (relabel embedRetry))

theorem DataObserved.paired {xs ys : List (Observation Log)}
    (agree : WriterAgreement a d layout) (states : Same q q')
    (left : DataObserved a layout ring q xs) (right : DataObserved d layout ring q' ys) :
    xs = ys := by
  have reset : q.has 2048 = q'.has 2048 := by simp only [State.has,states.flags]
  cases left with
  | reset stop =>
    cases right with
    | reset => rfl
    | retry go _ => exact (go (reset.symm.trans stop)).elim
  | retry go seen =>
    cases right with
    | reset stop => exact (go (reset.trans stop)).elim
    | retry _ other => rw [RetryObserved.paired agree states seen other]

theorem throughData (e : Loaded l a) (img : Images a layout ring)
    (src : DataAt l a s 638 (afterControls a.b (bytes a a.initial))) :
    ∃ t, ∃ xs : List (Observation Log),
      Route engine .linuxRV a.b (children img)
        ((resetFlagLog a.b).map Observation.step ++ xs) s t ∧
      DataObserved a layout ring (afterControls a.b (bytes a a.initial)) xs ∧
      cost (chargeLog .linuxRV) xs ≤ 168*a.b.q.arena + 48*a.b.q.queue.written + 4908 ∧
      DataAt l a t 998 (finalState a.b (bytes a a.initial)) := by
  obtain ⟨v,head,next⟩ := checkResetSent e (children img) src
  rw [finalState_eq]
  by_cases reset : (afterControls a.b (bytes a a.initial)).has 2048 = true
  · rw [if_pos reset] at next
    rw [if_pos reset]
    refine ⟨v,[],?_,.reset reset,Nat.zero_le _,next⟩
    erw [List.append_nil];exact head
  · rw [if_neg reset] at next
    rw [if_neg reset]
    obtain ⟨t,xs,run,obs,bound,result⟩ := throughLoss e img.writer img.remove next
      (priorControls e.geometry _) (afterControls_valid e.geometry _)
    refine ⟨t,xs.map (relabel embedRetry),head.append (embedRoute img run),.retry reset obs,?_,result⟩
    rw [costRelabel embedRetry (retryCost .linuxRV) (chargeLog .linuxRV) (fun _ => rfl)]
    exact bound

end Quic.StreamOut.RISCV64
