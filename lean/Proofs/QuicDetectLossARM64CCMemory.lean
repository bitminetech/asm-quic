import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64Triple
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {off : Nat}

private theorem cc_fields {u v w x y z : Address} (a : u = x) (b : v = y) (c : w = z) :
    CCLost.CongestionState.mk u v w = CCLost.CongestionState.mk x y z := by rw [a,b,c]

theorem CCStart.values (h : CCStart a s) (e : Loaded l a) :
    CCLost.ARM64.before s = congestion (arena a s) a.input.c ∧
    CCLost.ARM64.sent s = lossWord a.input.x := by
  have view : View (buffers a) (arena a s) (arena a s) := fun _ _ => rfl
  have old : CCLost.ARM64.before s = congestion (arena a s) a.input.c := by
    have conn : CCLost.ARM64.conn s = connection a := h.conn
    rw [CCLost.ARM64.before,conn]
    exact cc_fields
      (prior_word (s := s) view e (a.input.connField 2248 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2232 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2240 (by decide) (by decide)))
  have send : CCLost.ARM64.sent s = lossWord a.input.x := by
    have ptr : CCLost.ARM64.sentPtr s = workWord (buffers a) 0 := h.arg
    rw [CCLost.ARM64.sent,ptr]
    exact h.word
  exact ⟨old,send⟩

theorem CCStart.memory (h : CCStart a s) (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (mem : t.mem = CCLost.ARM64.referenceMemory s) :
    MemoryFrame (buffers a).ram.Contains s.mem t.mem ∧
    View (buffers a) (arena a t) (ccResult (arena a s) a.input.c a.input.x) := by
  have view : View (buffers a) (arena a s) (arena a s) := fun _ _ => rfl
  obtain ⟨old,send⟩ := h.values e
  have now : CCLost.ARM64.now s = clockW a.input.x := by
    have ptr : CCLost.ARM64.nowPtr s = (buffers a).state+208 := h.now
    rw [CCLost.ARM64.now,ptr]
    exact (prior_word (s := s) view e a.input.nowField).trans
      (Progress.endTime (a := a.input) h.progress valid)
  unfold CCLost.ARM64.referenceMemory at mem
  dsimp only at mem
  have conn : CCLost.ARM64.conn s = connection a := h.conn
  rw [old,send,now,conn] at mem
  unfold ccResult
  dsimp only
  split
  · rename_i yes
    rw [if_pos yes] at mem
    exact threeWrites (s := s) (t := t) e
      (a.input.connField 2248 (by decide) (by decide)) (a.input.connField 2240 (by decide) (by decide)) (a.input.connField 2232 (by decide) (by decide))
      _ _ _ mem
  · rename_i no
    rw [if_neg no] at mem
    unfold arena
    rw [mem]
    exact ⟨MemoryFrame.refl _ _,fun _ _ => rfl⟩

end Quic.DetectLoss.Machine.ARM64
