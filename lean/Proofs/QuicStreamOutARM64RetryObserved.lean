import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64RetryCall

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

def retryResult (a : Invocation os) (q : Quic.StreamOut.State) :=
  frameResult a.b (bytes a.initial.mem) q (lossJob q)

inductive RetryObserved (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) :
    Quic.StreamOut.State → List (Observation RetryLog) → Prop where
  | finish {q : Quic.StreamOut.State} {xs : List (Observation WriterLog)}
      (empty : q.losses.count = 0) (seen : FinishObserved a layout ring q xs) :
      RetryObserved a layout ring q
        ((lossCountLog a.b).map Observation.step ++ retryLift xs)
  | stop {q : Quic.StreamOut.State} {log : WriterLog} (pending : q.losses.count ≠ 0)
      (seen : WriterObserved a layout ring q (lossJob q) log)
      (failed : reply (retryResult a q) ≠ .sent) :
      RetryObserved a layout ring q (lossRequest os.profile a.b (reply (retryResult a q)) log)
  | send {q : Quic.StreamOut.State} {log : WriterLog} {xs : List (Observation RetryLog)}
      (pending : q.losses.count ≠ 0) (seen : WriterObserved a layout ring q (lossJob q) log)
      (sent : reply (retryResult a q) = .sent)
      (tail : RetryObserved a layout ring (resumed a.b q (retryResult a q)) xs) :
      RetryObserved a layout ring q
        ((lossRequest os.profile a.b (reply (retryResult a q)) log ++
          lossAdvance os.profile a.b q (retryResult a q).report.1) ++ xs)

def retryBudget (b : Buffers) (calls : Nat) :=
  calls * (24*b.q.arena + 8*b.q.queue.written + 714) +
    (48*b.q.arena + 8*b.q.queue.written + 1338)

end Quic.StreamOut.ARM64
