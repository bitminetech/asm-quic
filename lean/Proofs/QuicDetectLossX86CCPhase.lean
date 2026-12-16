import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86CCResume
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

inductive CCPhase (a : Invocation os) (d : Children l) (s : Cpu) :
    Option (List CCLost.TraceEvent) → Cpu → Prop where
  | skip {t} (zero : lastLoss a.input.x = 0)
      (test : Steps (buffers a).entry (skipCCTrace (buffers a)) s t) :
      CCPhase a d s none t
  | call {u v es t} (nz : lastLoss a.input.x ≠ 0)
      (test : Steps (buffers a).entry (skipCCTrace (buffers a)) s u)
      (setup : Steps (buffers a).entry (ccSetup (buffers a)) u v)
      (entry : CCStart a v)
      (child : CCRun (d.load .congestion) v es t) (bound : es.length ≤ 16) :
      CCPhase a d s (some es) t

theorem cc_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
     (z : CCEnv a d) (h : Scanning a s a.input.x.occupied.length 636) :
    ∃ log t, CCPhase a d s log t ∧ PCFrame a t 664 := by
  obtain ⟨u,test,hu⟩ := cc_test e targets valid (h.finalWords valid)
  by_cases zero : lastLoss a.input.x = 0
  · rw [if_pos zero] at hu
    refine ⟨_,u,.skip zero test,hu.toControl,hu.pc,⟨_,hu.progress,?_⟩,hu.connPtr,hu.span⟩
    rw [CongestionEffect,if_pos zero]
    exact fun _ _ => rfl
  · rw [if_neg zero] at hu
    obtain ⟨v,setup,hv⟩ := cc_start e targets hu
    obtain ⟨es,t,child,bound,ht⟩ := hv.resume e valid zero z
    exact ⟨_,t,.call zero test setup hv child bound,ht⟩

end Quic.DetectLoss.Machine.X86_64
