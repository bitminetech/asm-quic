import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64RetryObserved

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {layout : WriterMap os.profile} {d : Invocation os} {q' : Quic.StreamOut.State}


theorem WriterAgreement.lost {x y : WriterLog} (agree : WriterAgreement a d layout)
    (states : Same q q')
    (left : WriterObserved a layout ring q (lossJob q) x)
    (right : WriterObserved d layout ring q' (lossJob q') y) :
    x = y ∧ reply (retryResult a q) = reply (retryResult d q') ∧
    (retryResult a q).report = (retryResult d q').report ∧
    Same (resumed a.b q (retryResult a q)) (resumed d.b q' (retryResult d q')) := by
  rw [← sameJob states] at right
  obtain ⟨logs,agreeOut⟩ := agree.paired states left right
  unfold retryResult
  rw [← agree.buffers] at agreeOut ⊢
  rw [← sameJob states]
  exact ⟨logs,sameReply agreeOut,agreeOut.metadata.2.1,sameResume states agreeOut⟩

theorem sameAdvance (buffers : a.b = d.b) (states : Same q q') (count : Nat) :
    lossAdvance os.profile a.b q count = lossAdvance os.profile d.b q' count := by
  unfold lossAdvance
  rw [buffers,sameJob states,states.losses]

theorem RetryObserved.paired {xs ys : List (Observation RetryLog)}
    (agree : WriterAgreement a d layout) (states : Same q q')
    (left : RetryObserved a layout ring q xs) (right : RetryObserved d layout ring q' ys) :
    xs = ys := by
  have buffers := agree.buffers
  induction left generalizing q' ys with
  | finish empty seen =>
    have zero : q'.losses.count = 0 := by rw [← states.losses];exact empty
    cases right with
    | finish _ other => rw [buffers,FinishObserved.paired agree states seen other]
    | stop pending _ _ | send pending _ _ _ => exact (pending zero).elim
  | stop pending seen failed =>
    cases right with
    | finish empty _ => exact (pending (by rw [states.losses];exact empty)).elim
    | stop _ other _ =>
      obtain ⟨logs,kind,_⟩ := agree.lost states seen other
      rw [buffers,logs,kind]
    | send _ other ok _ =>
      exact (failed ((agree.lost states seen other).2.1.trans ok)).elim
  | send pending seen ok tail ih =>
    cases right with
    | finish empty _ => exact (pending (by rw [states.losses];exact empty)).elim
    | stop _ other failed =>
      exact (failed ((agree.lost states seen other).2.1.symm.trans ok)).elim
    | send _ other _ rest =>
      obtain ⟨logs,kind,report,next⟩ := agree.lost states seen other
      rw [ih next rest,sameAdvance buffers states,report,kind,logs,buffers]

end Quic.StreamOut.ARM64
