import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64Finish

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

structure WriterAgreement (a d : Invocation os) (layout : WriterMap os.profile) : Prop where
  buffers : a.b = d.b
  calls : a.calls = d.calls
  pub : a.publicHeader = d.publicHeader
  headers : ∀ state transfer,
    StreamFrame.Registered.HeaderAgreement (writer a.b a.calls layout state transfer)
      (bytes a.initial.mem) (bytes d.initial.mem) a.publicHeader

theorem WriterAgreement.paired {x y : WriterLog} (agree : WriterAgreement a d layout)
    (states : Same q q')
    (left : WriterObserved a layout ring q job x) (right : WriterObserved d layout ring q' job y) :
    x = y ∧ StreamFrame.SameOutput (request a.b.q q job.offset job.count job.fin)
      (frameResult a.b (bytes a.initial.mem) q job) (frameResult d.b (bytes d.initial.mem) q' job) :=
  left.paired right agree.buffers agree.calls agree.pub states (agree.headers _ _)

theorem FinObserved.paired {xs ys : List (Observation WriterLog)}
    (agree : WriterAgreement a d layout) (states : Same q q')
    (left : FinObserved a layout ring q xs) (right : FinObserved d layout ring q' ys) :
    xs = ys ∧ FinNext.SameNext (finNext a.b (bytes a.initial.mem) q)
      (finNext d.b (bytes d.initial.mem) q') := by
  have flags : q.has 128 = q'.has 128 := by simp only [State.has,states.flags]
  have sent := states.sent
  have same := agree.buffers
  cases left with
  | absent no =>
    cases right with
    | absent no' =>
      unfold finNext
      rw [if_neg (fun h => no h.1),if_neg (fun h => no' h.1)]
      exact ⟨by rw [same],.more states⟩
    | early lost _ | attempt lost _ _ => exact (no (flags.trans lost)).elim
  | early lost before =>
    cases right with
    | absent no => exact (no (flags.symm.trans lost)).elim
    | early lost' before' =>
      unfold finNext
      rw [if_neg (fun h => Nat.not_le_of_gt before h.2),if_neg (fun h => Nat.not_le_of_gt before' h.2)]
      exact ⟨by rw [same],.more states⟩
    | attempt _ full _ =>
      rw [← same,← sent] at full
      exact (Nat.not_le_of_gt before full).elim
  | attempt lost full observed =>
    cases right with
    | absent no => exact (no (flags.symm.trans lost)).elim
    | early _ before =>
      rw [← same,← sent] at before
      exact (Nat.not_le_of_gt before full).elim
    | attempt lost' full' observed' =>
      unfold finNext
      rw [if_pos ⟨lost,full⟩,if_pos ⟨lost',full'⟩]
      rw [← same] at observed'
      obtain ⟨logs,answers⟩ := agree.paired states observed observed'
      rw [← same] at answers ⊢
      exact ⟨by rw [logs,sameReply answers],samePostRetry states answers⟩

end Quic.StreamOut.ARM64
