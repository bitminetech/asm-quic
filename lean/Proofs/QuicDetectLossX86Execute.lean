import Expected.QuicDetectLossX86Checked
import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86PCPhase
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

variable {z : Deployment l a}

theorem Ready.targets (r : Ready l a z) : Targets (buffers a) := by
  have entry (k : Site) : canonical (childEntry (buffers a) k) = true := by
    rw [← destination (bound_calls r.loaded z.calls)]
    cases k with
    | space => exact (r.space.executable _ ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide : 0 < 22)⟩).2
    | record => exact (r.lookup.executable _ ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide : 0 < 41)⟩).2
    | retire =>
      apply (r.image.executable _ _).2
      refine ⟨Nat.le_refl _,Nat.lt_add_of_pos_right ?_⟩
      rw [RecordGone.X86_64.code_size];decide
    | congestion => exact (r.cc.executable _ ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide : 0 < 62)⟩).2
    | persistent => exact (r.pc.executable _ ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by decide : 0 < 108)⟩).2
  exact ⟨entry .space,entry .record,entry .retire,entry .congestion,entry .persistent⟩

inductive Execution (a : Invocation os) (z : Deployment l a) : Cpu → Prop where
  | invalid {t} (bad : 2 < a.input.x.space)
      (run : Steps (buffers a).entry (rejectTrace (buffers a)) a.initial t) : Execution a z t
  | quiet {u v t xs} (valid : a.input.x.space ≤ 2)
      (short : (a.input.x.largestAcked = none ∧ xs = afterSpace a ++ successTrace (buffers a)) ∨
        (a.input.x.largestAcked ≠ none ∧ a.input.x.occupied = [] ∧ xs = toRing a ++ quietTrace (buffers a)))
      (lead : Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u)
      (entry : SpaceStart a u) (call : SpaceRun (z.calls.load .space) u (pnTrace a) v)
      (exit : Steps (buffers a).entry xs v t) : Execution a z t
  | scan {ack u v w q b c f t logs cc pc} (valid : a.input.x.space ≤ 2)
      (someAck : a.input.x.largestAcked = some ack) (ne : a.input.x.occupied ≠ [])
      (lead : Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u)
      (entry : SpaceStart a u) (call : SpaceRun (z.calls.load .space) u (pnTrace a) v)
      (setup : Steps (buffers a).entry (toScan a) v w)
      (rounds : ScanRounds a z.retirement ack 0 w logs q)
      (length : logs.length = a.input.x.occupied.length)
      (test : Steps (buffers a).entry (scanTestTrace (buffers a) (connection a)) q b)
      (reno : CCPhase a z.calls b cc c)
      (persist : PCPhase a z.calls c pc f)
      (exit : Steps (buffers a).entry (successTrace (buffers a)) f t) : Execution a z t

theorem detector_run (r : Ready l a z) :
    ∃ t, Execution a z t ∧ Returned a t ∧
      Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  have e := r.loaded
  have targets := r.targets
  by_cases valid : a.input.x.space ≤ 2
  · cases someAck : a.input.x.largestAcked with
    | none =>
      obtain ⟨u,v,t,lead,entry,call,exit,ret,eff⟩ := no_ack_run e targets valid someAck r.space
      exact ⟨t,.quiet valid (.inl ⟨someAck,rfl⟩) lead entry call exit,ret,eff⟩
    | some ack =>
      have present : a.input.x.largestAcked ≠ none := by simp [someAck]
      by_cases empty : a.input.x.occupied = []
      · obtain ⟨u,v,t,lead,entry,call,exit,ret,eff⟩ := empty_run e targets valid present empty r.space
        exact ⟨t,.quiet valid (.inr ⟨present,empty,rfl⟩) lead entry call exit,ret,eff⟩
      · obtain ⟨u,v,w,lead,entry,call,setup,start⟩ := through_setup e targets valid present empty r.space
        obtain ⟨logs,q,b,rounds,len,test,hb⟩ := scan_run e targets valid r.storage someAck
          r.lookup r.image z.retirement start
        obtain ⟨cc,c,reno,hc⟩ := cc_run e targets valid r.cc hb
        obtain ⟨pc,f,t,persist,exit,ret,eff⟩ := pc_run e targets valid empty present r.pc hc
        exact ⟨t,.scan valid someAck empty lead entry call setup rounds len test reno persist exit,ret,eff⟩
  · have bad := Nat.lt_of_not_ge valid
    obtain ⟨t,run,ret,eff⟩ := reject_run e targets bad
    exact ⟨t,.invalid bad run,ret,eff⟩

end Quic.DetectLoss.Machine.X86_64
