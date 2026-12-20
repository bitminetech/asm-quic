import Proofs.QuicStreamOutFinishPrior
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86FreshPair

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

variable {layout : WriterMap os.profile}

theorem throughFinish (e : Loaded l a) (img : WriterImage a layout ring)
    (src : DataAt a s 1011 q) (prior : Prior a.b.q q) :
    ∃ t log, Route engine os.profile a.b (writerChild a layout ring) log s t ∧
      FinishObserved a layout ring q log ∧
      cost (writerCost os.profile) log ≤ 48*a.b.q.arena + 8*a.b.q.queue.written + 1334 ∧
      DataAt a t 1339 (finish a.b.q (originalView a.b (bytes a.initial.mem)) q) := by
  obtain ⟨u,head,first,obs,bound,after⟩ := throughFin e img src
  simp only [finishFrom]
  cases eq : finNext a.b (bytes a.initial.mem) q with
  | done v =>
    rw [eq] at after
    refine ⟨u,head,first,⟨head,[],obs,?_,(List.append_nil head).symm⟩,by omega,after⟩
    rw [eq]
    exact .stop v
  | more v =>
    rw [eq] at after
    obtain ⟨t,tail,last,seen,budget,result⟩ := throughFresh e img after (finPrior prior eq)
    refine ⟨t,_,first.append last,⟨head,tail,obs,?_,rfl⟩,?_,result⟩
    · rw [eq]
      exact .more seen
    · erw [costAppend]
      unfold allowance at budget
      omega

end Quic.StreamOut.X86_64
