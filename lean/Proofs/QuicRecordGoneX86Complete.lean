import Proofs.QuicRecordGoneX86Limit
import Proofs.QuicRecordGoneX86Visible
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {z : Deployment l a}

structure Completed (a : Invocation os) (z : Deployment l a) (log : History) (t : Cpu) : Prop where
  path : Checked a z log t
  abi : Returned a t
  result : Result (buffers a).extent (arena a a.initial) (input a) (arena a t)
  first : log.start = startLog a
  trace : Displayed a 0 log.rounds
  size : log.rounds.length = (frames a).length
  last : log.exit = exitTrace (buffers a)
  limit : log.count ≤ 160 + 6 * (2240 + 2448 * (buffers a).extent)

theorem total (r : Ready l a z) : ∃ log t, Completed a z log t := by
  obtain ⟨s,start,cur,prev⟩ := start_run r
  obtain ⟨logs,u,freed,loop,fin,eff,live,shown,size,bound⟩ :=
    loop_run r (frames a).length (Nat.zero_add _) cur prev Released.nil
  obtain ⟨t,exit,abi,view⟩ := exit_run r fin
  refine ⟨⟨startLog a,logs,exitTrace (buffers a)⟩,t,
    ⟨s,u,start,loop,exit⟩,abi,⟨freed,progress_transport eff view,live.move view⟩,
    rfl,shown,size,rfl,?_⟩
  have count : (frames a).length ≤ 6 := frames_le a.input.valid
  have pre := startLimit a
  have tail := exitLimit (buffers a)
  have main := Nat.le_trans bound (Nat.mul_le_mul_right _ count)
  change (startLog a).count + (logs.map FrameLog.count).sum + (exitTrace (buffers a)).length ≤
    160 + 6 * budget (buffers a)
  omega

theorem arbitrary (r : Ready l a z) (run : rawReturn a z t) :
    ∃ log, Completed a z log t := by
  obtain ⟨log,u,done⟩ := total r
  cases done.path.unique r.loaded done.abi run
  exact ⟨log,done⟩

theorem Completed.sameTrace {b : Invocation os} {l' : Load os.profile} {y : Deployment l' b}
    {h j : History} (left : Completed a z h s) (right : Completed b y j t)
    (eq : matching a b) : h = j := by
  have count := congrArg Header.count eq.head
  dsimp only [header] at count
  change (frames a).length = (frames b).length at count
  have size := left.size.trans (count.trans right.size.symm)
  have rounds := left.trace.equal eq right.trace size
  have start := left.first.trans (eq.start.trans right.first.symm)
  have tail := left.last.trans ((congrArg exitTrace eq.layout).trans right.last.symm)
  cases h
  cases j
  simp only [History.mk.injEq]
  exact ⟨start,rounds,tail⟩

end Quic.RecordGone.X86_64