import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86Branches

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

def rejoinPC : Selector → Nat
  | .lost => 942
  | .finish => 1049
  | .fresh => 1308

def rejoinLog (p : Profile) (b : Buffers) (sel : Selector) : List Event :=
  if sel = .lost then chooseLostLog p b
  else chooseLostLog p b ++ chooseFinishLog p b

theorem rejoinScope (e : Loaded l a) (sel : Selector) :
    Scoped os.profile a.b (rejoinLog os.profile a.b sel) := by
  unfold rejoinLog
  split
  · exact chooseLostScope e
  · exact (chooseLostScope e).append (chooseFinishScope e)

theorem rejoin {i : Nat} (e : Loaded l a) (h : Active a s 1286 i)
    (stored : wordAt (bytes s.mem) (cell os.profile a.b 80) = tag)
    (code : tag.setWidth 32 = sel.word.setWidth 32) (count : s.regs.rax = BitVec.ofNat 64 ans.report.1) :
    ∃ t, Path engine os.profile a.b (rejoinLog os.profile a.b sel) s t ∧
      Active a t (rejoinPC sel) i ∧ bytes t.mem = bytes s.mem ∧ t.regs.rax = BitVec.ofNat 64 ans.report.1 := by
  obtain ⟨u,first,h1,mu,tag1,n1⟩ := chooseLost e h stored code count
  unfold rejoinLog
  by_cases yes : sel = .lost
  · rw [if_pos yes] at h1 ⊢
    rw [yes,rejoinPC]
    exact ⟨_,first,h1,mu,n1⟩
  rw [if_neg yes] at h1 ⊢
  obtain ⟨t,next,h2,mt,_,n2⟩ := chooseFinish e h1 (by rw [mu];exact stored) tag1 n1
  have pc : (if sel = .finish then 1049 else 1308) = rejoinPC sel := by
    cases sel <;> first | contradiction | rfl
  rw [pc] at h2
  exact ⟨_,first.append next,h2,mt.trans mu,n2⟩

def responseLog (p : Profile) (b : Buffers) (sel : Selector) : Reply → List Event
  | .failed => testStatusLog p b
  | .deferred => testStatusLog p b ++ testAdvanceLog p b
  | .sent => testStatusLog p b ++ testAdvanceLog p b ++ advanceCursorLog p b ++ rejoinLog p b sel

theorem responseScope (e : Loaded l a) (sel : Selector) (kind : Reply) :
    Scoped os.profile a.b (responseLog os.profile a.b sel kind) := by
  cases kind
  · exact testStatusScope e
  · exact (testStatusScope e).append (testAdvanceScope e)
  · exact (((testStatusScope e).append (testAdvanceScope e)).append (advanceCursorScope e)).append
      (rejoinScope e sel)

theorem responseBound (p : Profile) (b : Buffers) (sel : Selector) (kind : Reply) :
    (responseLog p b sel kind).length ≤ 11 := by
  cases kind <;> cases sel <;> simp [responseLog,rejoinLog,testStatusLog,testAdvanceLog,
    advanceCursorLog,chooseLostLog,chooseFinishLog]

def responsePC (sel : Selector) (kind : Reply) :=
  if kind = .sent then rejoinPC sel else 1339

theorem respond (e : Loaded l a) (src : Dispatched a q job sel tag ans s)
    (eq : frameResult a.b (bytes a.initial.mem) q job = ans) :
    ∃ t, Path engine os.profile a.b (responseLog os.profile a.b sel (reply ans)) s t ∧
      Active a t (responsePC sel (reply ans)) (afterFrame a.b q job ans).wire.length ∧
      bytes t.mem = bytes s.mem ∧ (reply ans = .sent → t.regs.rax = BitVec.ofNat 64 ans.report.1) := by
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
  obtain ⟨w,move,h3,mw,num3⟩ := advanceCursor (job := job) (ans := ans) e h2 amt
    (by rw [mv,mu];exact count)
  have stored : wordAt (bytes w.mem) (cell os.profile a.b 80) = tag := by
    rw [mw,mv,mu]
    exact src.saved.value _ _ (List.mem_append_right _ (List.mem_cons_self ..))
  obtain ⟨t,last,h4,mt,n⟩ := rejoin (ans := ans) e h3 stored code2 num3
  rw [sent]
  exact ⟨_,((first.append check).append move).append last,h4,
    mt.trans (mw.trans (mv.trans mu)),fun _ => n⟩

end Quic.StreamOut.X86_64
