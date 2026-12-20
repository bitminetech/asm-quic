import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Branches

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

def rejoinPC : Selector → Nat
  | .lost => 686
  | .finish => 760
  | .fresh => 948

def rejoinLog (b : Buffers) (sel : Selector) : List Event :=
  if sel = .lost then chooseLostLog b
  else chooseLostLog b ++ chooseFinishLog b

theorem rejoinScope (e : Loaded l a) (sel : Selector) :
    Scoped .linuxRV a.b (rejoinLog a.b sel) := by
  unfold rejoinLog
  split
  · exact chooseLostScope e
  · exact (chooseLostScope e).append (chooseFinishScope e)

theorem rejoin {i : Nat} (e : Loaded l a) (h : Active l a s 938 i)
    (code : HasWord s 22 sel.word) (count : HasWord s 10 (BitVec.ofNat 64 ans.report.1)) :
    ∃ t, Path engine .linuxRV a.b (rejoinLog a.b sel) s t ∧
      Active l a t (rejoinPC sel) i ∧ bytes a t = bytes a s ∧ HasWord t 10 (BitVec.ofNat 64 ans.report.1) := by
  obtain ⟨u,first,h1,mu,tag1,n1⟩ := chooseLost e h code count
  unfold rejoinLog
  by_cases yes : sel = .lost
  · rw [if_pos yes] at h1 ⊢
    rw [yes,rejoinPC]
    exact ⟨_,first,h1,mu,n1⟩
  rw [if_neg yes] at h1 ⊢
  obtain ⟨t,next,h2,mt,_,n2⟩ := chooseFinish e h1 tag1 n1
  have pc : (if sel = .finish then 760 else 948) = rejoinPC sel := by
    cases sel <;> first | contradiction | rfl
  rw [pc] at h2
  exact ⟨_,first.append next,h2,mt.trans mu,n2⟩

def responseLog (b : Buffers) (sel : Selector) : Reply → List Event
  | .failed => testStatusLog b
  | .deferred => testStatusLog b ++ testAdvanceLog b
  | .sent => testStatusLog b ++ testAdvanceLog b ++ advanceCursorLog b ++ rejoinLog b sel

theorem responseScope (e : Loaded l a) (sel : Selector) (kind : Reply) :
    Scoped .linuxRV a.b (responseLog a.b sel kind) := by
  cases kind
  · exact testStatusScope e
  · exact (testStatusScope e).append (testAdvanceScope e)
  · exact (((testStatusScope e).append (testAdvanceScope e)).append (advanceCursorScope e)).append
      (rejoinScope e sel)

theorem responseBound (b : Buffers) (sel : Selector) (kind : Reply) :
    (responseLog b sel kind).length ≤ 11 := by
  cases kind <;> cases sel <;> simp [responseLog,rejoinLog,testStatusLog,testAdvanceLog,
    advanceCursorLog,chooseLostLog,chooseFinishLog]

def responsePC (sel : Selector) (kind : Reply) :=
  if kind = .sent then rejoinPC sel else 998

theorem respond (e : Loaded l a) (src : Dispatched l a q job sel tag ans s)
    (eq : frameResult a.b (bytes a a.initial) q job = ans) :
    ∃ t, Path engine .linuxRV a.b (responseLog a.b sel (reply ans)) s t ∧
      Active l a t (responsePC sel (reply ans)) (afterFrame a.b q job ans).wire.length ∧
      bytes a t = bytes a s ∧ (reply ans = .sent → HasWord t 10 (BitVec.ofNat 64 ans.report.1)) := by
  obtain ⟨u,first,h1,mu,code⟩ := testStatus e src
  by_cases bad : reply ans = .failed
  · have same := noFrame (b := a.b) (q := q) (job := job) (r := ans) (by rw [bad];decide)
    rw [if_pos bad] at h1
    rw [bad,same]
    exact ⟨_,first,h1,mu,by intro h;contradiction⟩
  rw [if_neg bad] at h1
  have ok := (failedStatus ans).mpr bad
  obtain ⟨count,amount⟩ := src.report ok
  obtain ⟨v,check,h2,mv,code2,amt⟩ := testAdvance e h1 eq ok
    (by rw [mu];exact count) (by rw [mu];exact amount) code
  by_cases empty : reply ans = .deferred
  · have same := noFrame (b := a.b) (q := q) (job := job) (r := ans) (by rw [empty];decide)
    rw [if_pos empty] at h2
    rw [empty,same]
    exact ⟨_,first.append check,h2,mv.trans mu,by intro h;contradiction⟩
  rw [if_neg empty] at h2
  have sent : reply ans = .sent := by
    cases h : reply ans with
    | failed => exact (bad h).elim
    | deferred => exact (empty h).elim
    | sent => rfl
  obtain ⟨w,move,h3,mw,code3,num3⟩ := advanceCursor (job := job) (ans := ans) e h2 amt
    (by rw [mv,mu];exact count) code2
  obtain ⟨t,last,h4,mt,n⟩ := rejoin (ans := ans) e h3 code3 num3
  rw [sent]
  exact ⟨_,((first.append check).append move).append last,h4,
    mt.trans (mw.trans (mv.trans mu)),fun _ => n⟩

end Quic.StreamOut.RISCV64
