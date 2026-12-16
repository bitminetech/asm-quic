import Proofs.QuicStreamAckedARM64RetryArgs
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

structure Retrying (a : Invocation os) (s : State) (r : Interval) : Prop
    extends Launched a .retry s where
  stateArg : reg s 0 = (streamPtr a)
  requestArg : reg s 1 = ((buffers a).arg os.profile)
  packet : Packed (buffers a) s.mem r 0

theorem launch_retry (e : Loaded l a) (h : LossArgs a s r) :
    let t := launch (buffers a) .retry s
    Steps (buffers a).entry [callEvent (buffers a) .retry] s t ∧ Retrying a t r ∧
      View (buffers a) (arena a t) (arena a s) := by
  obtain ⟨step,env,view⟩ := launch_site e h.toControl .retry h.pc
  exact ⟨step,⟨env,h.stateArg,h.requestArg,h.packet⟩,view⟩

def retryLog (p : Buffers) := localLog (retryTrace p) ++ localLog [callEvent p .retry]

theorem retry_run (e : Loaded l a) (d : Children l) (h : Moved a true s r) :
    ∃ t, Route a d (retryLog (buffers a)) s t ∧ Retrying a t r ∧
      View (buffers a) (arena a t) (arena a s) := by
  obtain ⟨u,step,args,first⟩ := retry_args e h
  obtain ⟨call,env,last⟩ := launch_retry e args
  refine ⟨_,Route.append (.straight step (retrySafe e.geometry)) (.straight call ?_),env,last.trans first⟩
  intro ev mem
  rw [List.mem_singleton] at mem
  subst ev
  exact callSafe e.geometry _

end Quic.StreamAcked.ARM64
