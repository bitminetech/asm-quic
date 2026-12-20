import Proofs.QuicStreamOutFinishPrior
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64FreshPair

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

theorem throughFinish (e : Loaded l a) (img : WriterImage a layout ring)
    (src : DataAt l a s 726 q) (prior : Prior a.b.q q) :
    ∃ t log, Route engine .linuxRV a.b (writerChild a layout ring) log s t ∧
      FinishObserved a layout ring q log ∧
      cost (writerCost .linuxRV) log ≤ 48*a.b.q.arena + 8*a.b.q.queue.written + 1334 ∧
      DataAt l a t 998 (finish a.b.q (originalView a.b (bytes a a.initial)) q) := by
  obtain ⟨u,head,first,obs,bound,after⟩ := throughFin e img src
  simp only [finishFrom]
  cases eq : finNext a.b (bytes a a.initial) q with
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

end Quic.StreamOut.RISCV64
