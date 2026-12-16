import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64CCResume
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

inductive CCPhase (a : Invocation) (d : Children l) (s : RAMMachine) :
    Option (List CCLost.TraceEvent) → RAMMachine → Prop where
  | skip {t} (zero : lastLoss a.input.x = 0)
      (test : Steps (buffers a).entry (skipCCTrace (buffers a)) s t) :
      CCPhase a d s none t
  | call {u v es t} (nz : lastLoss a.input.x ≠ 0)
      (test : Steps (buffers a).entry (skipCCTrace (buffers a)) s u)
      (setup : Steps (buffers a).entry (ccSetup (buffers a)) u v)
      (entry : CCStart a v)
      (child : CCRun a (d.load .congestion) v es t) (bound : es.length ≤ 16) :
      CCPhase a d s (some es) t

theorem cc_run (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (lookup : RecordEnv a d) (z : CCEnv a d) (h : Scanning a s a.input.x.occupied.length 448) :
    ∃ log t, CCPhase a d s log t ∧ PCFrame a t 466 := by
  obtain ⟨u,test,hu⟩ := cc_test e valid (h.finalWords valid)
  by_cases zero : lastLoss a.input.x = 0
  · rw [if_pos zero] at hu
    refine ⟨_,u,.skip zero test,hu.toControl,hu.pc,⟨_,hu.progress,?_⟩,hu.connPtr,hu.span⟩
    rw [CongestionEffect,if_pos zero]
    exact fun _ _ => rfl
  · rw [if_neg zero] at hu
    obtain ⟨v,setup,hv⟩ := cc_start e hu
    obtain ⟨es,t,child,bound,ht⟩ := hv.resume e valid zero lookup z
    exact ⟨_,t,.call zero test setup hv child bound,ht⟩

end Quic.DetectLoss.Machine.RISCV64
