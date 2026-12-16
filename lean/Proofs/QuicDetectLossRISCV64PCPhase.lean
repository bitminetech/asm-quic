import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64PCResume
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

inductive PCPhase (a : Invocation) (d : Children l) (s : RAMMachine) :
    Option (List CCLost.TraceEvent) → RAMMachine → Prop where
  | skip {t} (zero : span a.input.x = 0)
      (test : Steps (buffers a).entry (skipPCTrace (buffers a)) s t) :
      PCPhase a d s none t
  | call {u v es t} (nz : span a.input.x ≠ 0)
      (test : Steps (buffers a).entry (skipPCTrace (buffers a)) s u)
      (setup : Steps (buffers a).entry (pcSetup (buffers a)) u v)
      (entry : PCStart a v)
      (child : PCRun a (d.load .persistent) v es t) (bound : es.length ≤ 39) :
      PCPhase a d s (some es) t

theorem pc_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ [])
    (ack : a.input.x.largestAcked ≠ none) (lookup : RecordEnv a d) (z : PCEnv a d) (h : PCFrame a s 466) :
    ∃ log u t, PCPhase a d s log u ∧ Steps (buffers a).entry (successTrace (buffers a)) u t ∧
      Returned a t ∧ Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  obtain ⟨u,test,hu⟩ := pc_test e valid ne h
  by_cases zero : span a.input.x = 0
  · rw [if_pos zero] at hu
    obtain ⟨t,ret,done,same⟩ := success_run e valid hu.toControl hu.pc
    refine ⟨_,u,t,.skip zero test,ret,done,hu.reduced.finish valid ack ?_⟩
    rw [PersistentEffect,if_pos zero]
    unfold arena
    rw [same]
    exact fun _ _ => rfl
  · rw [if_neg zero] at hu
    obtain ⟨v,setup,hv⟩ := pc_start e hu
    obtain ⟨es,w,child,bound,hw,pc,eff⟩ := hv.resume e valid ne zero ack lookup z
    obtain ⟨t,ret,done,same⟩ := success_run e valid hw pc
    refine ⟨_,w,t,.call zero test setup hv child bound,ret,done,?_⟩
    unfold arena
    rw [same]
    exact eff

end Quic.DetectLoss.Machine.RISCV64
