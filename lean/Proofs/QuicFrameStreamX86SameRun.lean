import Proofs.QuicFrameStreamEquiv
import Expected.QuicFrameStreamX86Machine
import Proofs.QuicFrameStreamX86Issue

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


theorem sameRun {h : Header} (x : OnStreamFrame.Registered.Resources (a.b.receiver h) (bytes s.mem)) :
    (children a).run .receiver s t ↔
      OnStreamFrame.Registered.First Quic.OnStreamFrame.X86_64.engine os.profile (a.b.receiver h)
        (Quic.OnStreamFrame.X86_64.children (invoke a s h x)) s t := by
  refine receiverEquiv (by rfl) (by rfl) (by intro k; cases k <;> rfl) ?_
  intro k u v
  cases k with
  | limits => rfl
  | peer => exact peerEquiv (by rfl) (by rfl) (by intro j; cases j <;> rfl) (by intro j _ _; cases j <;> rfl)
  | segment =>
    apply exists_congr
    intro input
    exact segmentEquiv (by rfl) (by rfl) (by intro j; cases j <;> rfl) (by intro j _ _; cases j <;> rfl)

end Quic.FrameStream.X86_64
