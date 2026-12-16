import Expected.QuicDetectLossCost
import Expected.QuicDetectLossX86Checked
import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SafeFinal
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

def fullLog (a : Invocation os) (ack : Nat) (logs : List (Option RecordGone.X86_64.History))
    (cc pc : Option (List CCLost.TraceEvent)) : History :=
  let p := buffers a
  pnLog a ++ [.block (toScan a)] ++ allSlots a ack 0 logs ++
    [.block (scanTestTrace p (connection a))] ++ ccLog p cc ++ pcLog p pc ++ [.block (successTrace p)]

inductive Shown (a : Invocation os) (z : Deployment l a) : History → Prop where
  | invalid (bad : 2 < a.input.x.space) : Shown a z [.block (rejectTrace (buffers a))]
  | missing (valid : a.input.x.space ≤ 2) (absent : a.input.x.largestAcked = none) :
      Shown a z (pnLog a ++ [.block (afterSpace a ++ successTrace (buffers a))])
  | empty (valid : a.input.x.space ≤ 2) (present : a.input.x.largestAcked ≠ none)
      (zero : a.input.x.occupied = []) :
      Shown a z (pnLog a ++ [.block (toRing a ++ quietTrace (buffers a))])
  | scan {ack w q b c f logs cc pc} (valid : a.input.x.space ≤ 2)
      (someAck : a.input.x.largestAcked = some ack) (ne : a.input.x.occupied ≠ [])
      (rounds : ScanRounds a z.retirement ack 0 w logs q)
      (length : logs.length = a.input.x.occupied.length)
      (reno : CCPhase a z.calls b cc c)
      (persist : PCPhase a z.calls c pc f) : Shown a z (fullLog a ack logs cc pc)

theorem Execution.within (e : Loaded l a) (run : Execution a z t) :
    ∃ log, Shown a z log ∧ Within a z a.initial log t (budget (buffers a) a.input.x) := by
  cases run with
  | invalid bad steps =>
    exact ⟨_,.invalid bad,(Within.localBlock z steps (check_rejectTrace e)).raise (by unfold budget; omega)⟩
  | quiet valid short lead entry call exit =>
    have start := check_space (z := z) e lead entry call
    rcases short with ⟨absent,rfl⟩ | ⟨present,zero,rfl⟩
    · have last := Within.localBlock z exit ((check_afterSpace e).cat (check_successTrace e))
      exact ⟨_,.missing valid absent,(start.cat last).raise (by unfold budget; omega)⟩
    · have last := Within.localBlock z exit ((check_toRing e).cat (check_quietTrace e))
      exact ⟨_,.empty valid present zero,(start.cat last).raise (by unfold budget; omega)⟩
  | scan valid someAck ne lead entry call setup rounds length test reno persist exit =>
    have start := check_space (z := z) e lead entry call
    have stage := Within.localBlock z setup (check_toScan e valid ne)
    have loop := rounds.within (z := z) e valid
    rw [length,rowsLeft,(prefix_zero _).2] at loop
    have after := Within.localBlock z test (check_scanTestTrace e)
    have cc := reno.within (z := z) e
    have pc := persist.within (z := z) e
    have last := Within.localBlock z exit (check_successTrace e)
    refine ⟨_,.scan valid someAck ne rounds length reno persist,
      ((((((start.cat stage).cat loop).cat after).cat cc).cat pc).cat last).raise ?_⟩
    unfold budget perSlot retireBudget
    dsimp only
    omega

structure Completed (a : Invocation os) (z : Deployment l a) (log : History) (t : Cpu) : Prop where
  path : Checked a z log t
  abi : Returned a t
  result : Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t)
  shown : Shown a z log
  limit : count log ≤ budget (buffers a) a.input.x

theorem total (r : Ready l a z) : ∃ log t, Completed a z log t := by
  obtain ⟨t,run,ret,eff⟩ := detector_run r
  obtain ⟨log,shown,bounded⟩ := run.within r.loaded
  exact ⟨log,t,bounded.walk,ret,eff,shown,bounded.limit⟩

theorem arbitrary (r : Ready l a z) (run : rawReturn a z t) :
    ∃ log, Completed a z log t := by
  obtain ⟨log,u,done⟩ := total r
  cases done.path.unique r.loaded done.abi run
  exact ⟨log,done⟩


end Quic.DetectLoss.Machine.X86_64
