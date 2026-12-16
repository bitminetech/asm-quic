import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86PCCert
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {off : Nat}

private theorem recovery_fields {u v w x y z g h i u' v' w' x' y' z' g' h' i' : Address}
    (a1 : u = u') (a2 : v = v') (a3 : w = w') (a4 : x = x') (a5 : y = y')
    (a6 : z = z') (a7 : g = g') (a8 : h = h') (a9 : i = i') :
    PersistentCongestion.RecoveryState.mk u v w x y z g h i =
      PersistentCongestion.RecoveryState.mk u' v' w' x' y' z' g' h' i' := by
  rw [a1,a2,a3,a4,a5,a6,a7,a8,a9]

theorem PCStart.values (h : PCStart a s) (e : Loaded l a) :
    PersistentCongestion.X86_64.before s = recovery (arena a s) a.input.c ∧
    s.mem.readSize .q (PersistentCongestion.X86_64.spanPtr s) = spanWord a.input.x := by
  have view : View (buffers a) (arena a s) (arena a s) := fun _ _ => rfl
  constructor
  · have conn : PersistentCongestion.X86_64.conn s = connection a := h.conn
    unfold PersistentCongestion.X86_64.before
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
  · have arg : PersistentCongestion.X86_64.spanPtr s = slot (buffers a) 96 := h.arg
    rw [arg]
    exact h.span

theorem PCStart.summary (h : PCStart a s) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) :
    PersistentCongestion.Linked.ExactSummary (PersistentCongestion.X86_64.before s)
      (batch a.input.x.history (scanResult a.input.x).lost) (s.mem.readSize .q (PersistentCongestion.X86_64.spanPtr s)) := by
  obtain ⟨state,value⟩ := h.values e
  rw [state,value]
  exact a.input.exactSpan valid ne (h.reduced.sample valid)

end Quic.DetectLoss.Machine.X86_64
