import Proofs.QuicStreamOutRISCV64FinishPair
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Fresh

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

theorem FreshObserved.paired {xs ys : List (Observation WriterLog)}
    (agree : WriterAgreement a d layout) (states : Same q q')
    (left : FreshObserved a layout ring q xs) (right : FreshObserved d layout ring q' ys) :
    xs = ys := by
  have buffers := agree.buffers
  have start : freshStartLog a.b q = freshStartLog d.b q' := by
    rw [buffers,freshStartSame d.b states]
  have jobEq : freshJob a.b q = freshJob d.b q' := by
    rw [buffers,(wantSame d.b states).2]
  cases left with
  | empty skip =>
    cases right with
    | empty _ => rw [start]
    | attempt run _ => rw [jobEq] at skip;exact (run skip).elim
  | attempt run observed =>
    cases right with
    | empty skip => rw [← jobEq] at skip;exact (run skip).elim
    | attempt _ observed' =>
      rw [← jobEq] at observed'
      obtain ⟨logs,answers⟩ := agree.paired states observed observed'
      unfold freshLog
      simp only [start,jobEq] at answers ⊢
      rw [sameReply answers,answers.metadata.2.1,logs,buffers]

inductive TailObserved (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV) :
    FinNext → List (Observation WriterLog) → Prop where
  | stop (q : Quic.StreamOut.State) : TailObserved a layout ring (.done q) []
  | more {q : Quic.StreamOut.State} {xs : List (Observation WriterLog)}
      (seen : FreshObserved a layout ring q xs) : TailObserved a layout ring (.more q) xs

theorem TailObserved.paired {xs ys : List (Observation WriterLog)} {x y : FinNext}
    (agree : WriterAgreement a d layout) (states : x.SameNext y)
    (left : TailObserved a layout ring x xs) (right : TailObserved d layout ring y ys) :
    xs = ys := by
  cases states with
  | done _ => cases left;cases right;rfl
  | more h =>
    cases left with
    | more l =>
      cases right with
      | more r => exact FreshObserved.paired agree h l r

def FinishObserved (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV)
    (q : Quic.StreamOut.State) (log : List (Observation WriterLog)) :=
  ∃ head tail, FinObserved a layout ring q head ∧
    TailObserved a layout ring (finNext a.b (bytes a a.initial) q) tail ∧ log = head ++ tail

theorem FinishObserved.paired {xs ys : List (Observation WriterLog)}
    (agree : WriterAgreement a d layout) (states : Same q q')
    (left : FinishObserved a layout ring q xs) (right : FinishObserved d layout ring q' ys) :
    xs = ys := by
  obtain ⟨x,u,hx,hu,rfl⟩ := left
  obtain ⟨y,v,hy,hv,rfl⟩ := right
  obtain ⟨first,next⟩ := FinObserved.paired agree states hx hy
  rw [first,TailObserved.paired agree next hu hv]

end Quic.StreamOut.RISCV64
