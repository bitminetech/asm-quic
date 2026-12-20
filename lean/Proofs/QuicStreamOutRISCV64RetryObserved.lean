import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64RetryCall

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

def retryResult (a : Invocation) (q : Quic.StreamOut.State) :=
  frameResult a.b (bytes a a.initial) q (lossJob q)

inductive RetryObserved (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV) :
    Quic.StreamOut.State → List (Observation RetryLog) → Prop where
  | finish {q : Quic.StreamOut.State} {xs : List (Observation WriterLog)}
      (empty : q.losses.count = 0) (seen : FinishObserved a layout ring q xs) :
      RetryObserved a layout ring q
        ((lossCountLog a.b).map Observation.step ++ retryLift xs)
  | stop {q : Quic.StreamOut.State} {log : WriterLog} (pending : q.losses.count ≠ 0)
      (seen : WriterObserved a layout ring q (lossJob q) log)
      (failed : reply (retryResult a q) ≠ .sent) :
      RetryObserved a layout ring q (lossRequest a.b (reply (retryResult a q)) log)
  | send {q : Quic.StreamOut.State} {log : WriterLog} {xs : List (Observation RetryLog)}
      (pending : q.losses.count ≠ 0) (seen : WriterObserved a layout ring q (lossJob q) log)
      (sent : reply (retryResult a q) = .sent)
      (tail : RetryObserved a layout ring (resumed a.b q (retryResult a q)) xs) :
      RetryObserved a layout ring q
        ((lossRequest a.b (reply (retryResult a q)) log ++
          lossAdvance a q (retryResult a q).report.1) ++ xs)

def retryBudget (b : Buffers) (calls : Nat) :=
  calls * (24*b.q.arena + 8*b.q.queue.written + 714) +
    (48*b.q.arena + 8*b.q.queue.written + 1338)

end Quic.StreamOut.RISCV64
