import Proofs.QuicOnAckDetectorAgrees
import Proofs.QuicOnAckX86DetectBack
import Proofs.QuicOnAckAfterDetector

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

variable {t : Cpu}
open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)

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
  · change RecordGone.Same _ (DetectLoss.Machine.X86_64.arena c c.initial) _
    unfold DetectLoss.Machine.X86_64.arena
    rw [d.context.storage,d.context.initial,ha]
    exact first
  · rw [← ha'];exact d'.context.storage
  · rw [d'.context.connection,ha']
  · exact d'.context.config
  · exact d'.context.ring
  · change RecordGone.Same _ (DetectLoss.Machine.X86_64.arena c' c'.initial) _
    unfold DetectLoss.Machine.X86_64.arena
    rw [d'.context.storage,d'.context.initial,ha']
    exact second

end Quic.OnAck.X86_64
