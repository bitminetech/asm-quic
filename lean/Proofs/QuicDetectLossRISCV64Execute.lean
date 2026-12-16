import Expected.QuicDetectLossRISCV64Checked
import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64PCPhase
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

variable {z : Deployment l a}

inductive Execution (a : Invocation) (z : Deployment l a) : RAMMachine → Prop where
  | invalid {t} (bad : 2 < a.input.x.space)
      (run : Steps (buffers a).entry (rejectTrace (buffers a)) a.initial t) : Execution a z t
  | quiet {u v t xs} (valid : a.input.x.space ≤ 2)
      (short : (a.input.x.largestAcked = none ∧ xs = afterSpace a ++ successTrace (buffers a)) ∨
        (a.input.x.largestAcked ≠ none ∧ a.input.x.occupied = [] ∧ xs = toRing a ++ quietTrace (buffers a)))
      (lead : Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u)
      (entry : SpaceStart a u) (call : SpaceRun a (z.calls.load .space) u (pnTrace a) v)
      (exit : Steps (buffers a).entry xs v t) : Execution a z t
  | scan {ack u v w q b c f t logs cc pc} (valid : a.input.x.space ≤ 2)
      (someAck : a.input.x.largestAcked = some ack) (ne : a.input.x.occupied ≠ [])
      (lead : Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u)
      (entry : SpaceStart a u) (call : SpaceRun a (z.calls.load .space) u (pnTrace a) v)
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
  by_cases valid : a.input.x.space ≤ 2
  · cases someAck : a.input.x.largestAcked with
    | none =>
      obtain ⟨u,v,t,lead,entry,call,exit,ret,eff⟩ := no_ack_run e r.scratch valid someAck z.space
      exact ⟨t,.quiet valid (.inl ⟨someAck,rfl⟩) lead entry call exit,ret,eff⟩
    | some ack =>
      have present : a.input.x.largestAcked ≠ none := by simp [someAck]
      by_cases empty : a.input.x.occupied = []
      · obtain ⟨u,v,t,lead,entry,call,exit,ret,eff⟩ := empty_run e r.scratch valid present empty z.space
        exact ⟨t,.quiet valid (.inr ⟨present,empty,rfl⟩) lead entry call exit,ret,eff⟩
      · obtain ⟨u,v,w,lead,entry,call,setup,start⟩ := through_setup e r.scratch valid present empty z.space
        obtain ⟨logs,q,b,rounds,len,test,hb⟩ := scan_run e valid r.storage someAck
          z.lookup r.image z.retirement start
        obtain ⟨cc,c,reno,hc⟩ := cc_run e valid z.lookup r.cc hb
        obtain ⟨pc,f,t,persist,exit,ret,eff⟩ := pc_run e valid empty present z.lookup z.pc hc
        exact ⟨t,.scan valid someAck empty lead entry call setup rounds len test reno persist exit,ret,eff⟩
  · have bad := Nat.lt_of_not_ge valid
    obtain ⟨t,run,ret,eff⟩ := reject_run e r.scratch bad
    exact ⟨t,.invalid bad run,ret,eff⟩

end Quic.DetectLoss.Machine.RISCV64
