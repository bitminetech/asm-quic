import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86PCResume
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

inductive PCPhase (a : Invocation os) (d : Children l) (s : Cpu) :
    Option (List CCLost.TraceEvent) → Cpu → Prop where
  | skip {t} (zero : span a.input.x = 0)
      (test : Steps (buffers a).entry (skipPCTrace (buffers a)) s t) :
      PCPhase a d s none t
  | call {u v es t} (nz : span a.input.x ≠ 0)
      (test : Steps (buffers a).entry (skipPCTrace (buffers a)) s u)
      (setup : Steps (buffers a).entry (pcSetup (buffers a)) u v)
      (entry : PCStart a v)
      (child : PCRun a (d.load .persistent) v es t) (bound : es.length ≤ 25) :
      PCPhase a d s (some es) t

theorem pc_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ [])
    (ack : a.input.x.largestAcked ≠ none) (z : PCEnv a d) (h : PCFrame a s 664) :
    ∃ log u t, PCPhase a d s log u ∧ Steps (buffers a).entry (successTrace (buffers a)) u t ∧
      Returned a t ∧ Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  obtain ⟨u,test,hu⟩ := pc_test e targets valid ne h
  by_cases zero : span a.input.x = 0
  · rw [if_pos zero] at hu
    obtain ⟨t,ret,done,same⟩ := success_run e targets valid hu.toControl hu.pc
    refine ⟨_,u,t,.skip zero test,ret,done,hu.reduced.finish valid ack ?_⟩
    rw [PersistentEffect,if_pos zero]
    unfold arena
    rw [same]
    exact fun _ _ => rfl
  · rw [if_neg zero] at hu
    obtain ⟨v,setup,hv⟩ := pc_start e targets hu
    obtain ⟨es,w,child,bound,hw,pc,eff⟩ := hv.resume e valid ne zero ack z
    obtain ⟨t,ret,done,same⟩ := success_run e targets valid hw pc
    refine ⟨_,w,t,.call zero test setup hv child bound,ret,done,?_⟩
    unfold arena
    rw [same]
    exact eff

end Quic.DetectLoss.Machine.X86_64
