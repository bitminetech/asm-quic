import Proofs.QuicPersistentCongestionARM64Equal
import Expected.QuicDetectLossARM64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64PCCert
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

private theorem recovery_fields {u v w x y z g h i u' v' w' x' y' z' g' h' i' : Address}
    (a1 : u = u') (a2 : v = v') (a3 : w = w') (a4 : x = x') (a5 : y = y')
    (a6 : z = z') (a7 : g = g') (a8 : h = h') (a9 : i = i') :
    PersistentCongestion.RecoveryState.mk u v w x y z g h i =
      PersistentCongestion.RecoveryState.mk u' v' w' x' y' z' g' h' i' := by
  rw [a1,a2,a3,a4,a5,a6,a7,a8,a9]

theorem PCStart.values (h : PCStart a s) (e : Loaded l a) :
    PersistentCongestion.ARM64.before s = recovery (arena a s) a.input.c ∧
    s.mem.read64 (PersistentCongestion.ARM64.spanPtr s) = spanWord a.input.x := by
  have view : View (buffers a) (arena a s) (arena a s) := fun _ _ => rfl
  constructor
  · have conn : PersistentCongestion.ARM64.conn s = connection a := h.conn
    unfold PersistentCongestion.ARM64.before
    simp only [conn]
    exact recovery_fields
      (prior_word (s := s) view e (a.input.connField 2288 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2272 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2280 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2096 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2256 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2264 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2248 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2232 (by decide) (by decide)))
      (prior_word (s := s) view e (a.input.connField 2240 (by decide) (by decide)))
  · have arg : PersistentCongestion.ARM64.spanPtr s = slot (buffers a) 160 := h.arg
    rw [arg]
    exact h.span

theorem PCStart.summary (h : PCStart a s) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) :
    PersistentCongestion.Linked.ExactSummary (PersistentCongestion.ARM64.before s)
      (batch a.input.x.history (scanResult a.input.x).lost) (s.mem.read64 (PersistentCongestion.ARM64.spanPtr s)) := by
  obtain ⟨state,value⟩ := h.values e
  rw [state,value]
  exact a.input.exactSpan valid ne (h.reduced.sample valid)

end Quic.DetectLoss.Machine.ARM64
