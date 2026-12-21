import Proofs.QuicOnAckDetectorAgrees
import Proofs.QuicOnAckARM64DetectBack
import Proofs.QuicOnAckAfterDetector

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

variable {t : Arm64.State}
open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)

open Quic.DetectLoss.Registered (Ring)

def DetectShown (os : OS) (b : Buffers) (x : DetectLoss.Expected.Input) (ring : Ring)
    (m : Bytes) (log : DetectLog) :=
  ∃ a : Invocation os, ∃ z : DetectEnv a, ∃ s c t,
    a.b = b ∧ RecordGone.Same b.extent (arenaBytes b (bytes s.mem)) (arenaBytes b m) ∧
      Detection z x ring s c log t

theorem DetectShown.equal {b : Buffers} {x y : DetectLoss.Expected.Input}
    {ring : Ring} {u : Bytes} {left right}
    (h : DetectShown os b x ring m left) (j : DetectShown os b y ring u right)
    (agree : DetectorAgrees os.profile b ring x y m u) : left = right := by
  obtain ⟨a,_,_,c,_,ha,first,d⟩ := h
  obtain ⟨a',_,_,c',_,ha',second,d'⟩ := j
  apply d.sameTrace d'
  apply agree
  · rw [← ha];exact d.context.storage
  · rw [d.context.connection,ha]
  · exact d.context.config
  · exact d.context.ring
  · change RecordGone.Same _ (DetectLoss.Machine.ARM64.arena c c.initial) _
    unfold DetectLoss.Machine.ARM64.arena
    rw [d.context.storage,d.context.initial,ha]
    exact first
  · rw [← ha'];exact d'.context.storage
  · rw [d'.context.connection,ha']
  · exact d'.context.config
  · exact d'.context.ring
  · change RecordGone.Same _ (DetectLoss.Machine.ARM64.arena c' c'.initial) _
    unfold DetectLoss.Machine.ARM64.arena
    rw [d'.context.storage,d'.context.initial,ha']
    exact second

end Quic.OnAck.ARM64
