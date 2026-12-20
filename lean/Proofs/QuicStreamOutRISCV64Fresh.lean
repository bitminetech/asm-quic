import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Billed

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

variable {layout : WriterMap .linuxRV}

def freshLog (b : Buffers) (q : Quic.StreamOut.State)
    (kind : Reply) (n : Nat) (log : WriterLog) :=
  let first := (freshStartLog b q).map Observation.step ++ attemptLog b .fresh kind log
  if kind = .sent then first ++ (billLog b (freshJob b q) n).map Observation.step else first

inductive FreshObserved (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV)
    (q : Quic.StreamOut.State) : List (Observation WriterLog) → Prop where
  | empty (skip : (freshJob a.b q).count = 0 ∧ (freshJob a.b q).fin = false) :
      FreshObserved a layout ring q ((freshStartLog a.b q).map Observation.step)
  | attempt {log : WriterLog}
      (run : ¬ ((freshJob a.b q).count = 0 ∧ (freshJob a.b q).fin = false))
      (observed : WriterObserved a layout ring q (freshJob a.b q) log) :
      FreshObserved a layout ring q (freshLog a.b q
        (reply (frameResult a.b (bytes a a.initial) q (freshJob a.b q)))
        (frameResult a.b (bytes a a.initial) q (freshJob a.b q)).report.1 log)

theorem freshCost {kind : Reply} {log : WriterLog} (n : Nat)
    (budget : cost (writerCost .linuxRV) (attemptLog a.b .fresh kind log) ≤
      24*a.b.q.arena + 8*(freshJob a.b q).count + 636) :
    cost (writerCost .linuxRV) (freshLog a.b q kind n log) ≤
      24*a.b.q.arena + 8*allowance a.b.q q + 684 := by
  have first := freshStartLength a.b q
  have last := billLength a.b (freshJob a.b q) n
  have : (freshJob a.b q).count = allowance a.b.q q := rfl
  simp only [freshLog]
  split <;> simp only [costAppend,costSteps] <;> omega

theorem throughFresh (e : Loaded l a) (img : WriterImage a layout ring)
    (src : DataAt l a s 772 q) (prior : Prior a.b.q q) :
    ∃ t log, Route engine .linuxRV a.b (writerChild a layout ring) log s t ∧
      FreshObserved a layout ring q log ∧
      cost (writerCost .linuxRV) log ≤ 24*a.b.q.arena + 8*allowance a.b.q q + 684 ∧
      DataAt l a t 998 (fresh a.b.q (originalView a.b (bytes a a.initial)) q) := by
  obtain ⟨u,path,next⟩ := freshStart e src prior
  have head : Route engine .linuxRV a.b (writerChild a layout ring)
      ((freshStartLog a.b q).map Observation.step) s u := .block path (freshStartScope e q)
  by_cases skip : (freshJob a.b q).count = 0 ∧ (freshJob a.b q).fin = false
  · rw [if_pos skip] at next
    refine ⟨_,_,head,.empty skip,?_,?_⟩
    · erw [costSteps]
      have := freshStartLength a.b q
      omega
    · change allowance a.b.q q = 0 ∧ wantFin a.b.q q = false at skip
      rw [fresh,if_pos skip];exact next
  rw [if_neg skip] at next
  obtain ⟨m,selected,data⟩ := next
  obtain ⟨v,log,run,obs,costBound,returned⟩ := throughAttempt e img selected data
    (creditBound e.geometry q)
  let result := frameResult a.b (bytes a a.initial) q (freshJob a.b q)
  have seen := FreshObserved.attempt skip obs
  have bound := freshCost (a := a) (q := q) result.report.1 costBound
  have steps := head.append run
  have spec := freshEffect (ans := result) prior.toWithin rfl skip
  rw [spec]
  by_cases sent : reply result = .sent
  · obtain ⟨t,last,done⟩ := commitFresh e prior returned rfl sent
    rw [if_pos sent]
    refine ⟨t,_,?_,seen,bound,done⟩
    unfold freshLog
    dsimp only
    rw [if_pos sent]
    exact steps.append (.block last (billScope e _ _))
  · rw [if_neg sent]
    refine ⟨v,_,?_,seen,bound,returned.stopped sent⟩
    unfold freshLog
    dsimp only
    rw [if_neg sent]
    exact steps

end Quic.StreamOut.RISCV64
