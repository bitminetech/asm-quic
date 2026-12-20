import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64RetryObserved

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
    lossAdvance a q count = lossAdvance d q' count := by
  unfold lossAdvance
  rw [buffers,sameJob states,states.losses]
  unfold deletePath
  rw [buffers,deleteLog_eq buffers]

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

end Quic.StreamOut.RISCV64
