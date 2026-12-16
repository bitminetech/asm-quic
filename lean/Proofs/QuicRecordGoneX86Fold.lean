import Proofs.QuicRecordGoneX86Round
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {z : Deployment l a} {i : Nat} {old : List Nat}

inductive Displayed (a : Invocation os) : Nat → List FrameLog → Prop where
  | stop : Displayed a (frames a).length []
  | step {i log logs} (head : Shown a i log) (tail : Displayed a (i+1) logs) :
      Displayed a i (log :: logs)

theorem loop_run (r : Ready l a z) (fuel : Nat) (left : i + fuel = (frames a).length)
    (cursor : Cursor a s i 188)
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s))
    (released : Released (buffers a).extent (arena a s) old) :
    ∃ logs t retired, Loop a z s logs t ∧ Cursor a t (frames a).length 188 ∧
      Progress (buffers a).extent (arena a a.initial) (input a) (frames a).length retired (arena a t) ∧
      Released (buffers a).extent (arena a t) retired ∧ Displayed a i logs ∧
      logs.length = fuel ∧ (logs.map FrameLog.count).sum ≤ fuel * budget (buffers a) := by
  induction fuel generalizing i s old with
  | zero =>
    rw [Nat.add_zero] at left
    subst i
    exact ⟨[],s,old,.stop _,cursor,prev,released,.stop,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨log,u,freed,path,cur,eff,live,seen,len⟩ := round_run r cursor (by omega) prev released
    obtain ⟨logs,t,retired,rest,fin,final,ok,tail,count,limit⟩ :=
      ih (i := i+1) (by omega) cur eff live
    refine ⟨log :: logs,t,retired,.step path rest,fin,final,ok,.step seen tail,?_,?_⟩
    · rw [List.length_cons,count]
    · rw [List.map_cons,List.sum_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add limit len

def exitTrace (p : Buffers) := testTrace p ++ returnTrace p

theorem exit_run (r : Ready l a z) (cursor : Cursor a s (frames a).length 188) :
    ∃ t, Segment a (exitTrace (buffers a)) s t ∧ Returned a t ∧
      View (buffers a) (arena a t) (arena a s) := by
  obtain ⟨u,path,done,view⟩ := test_run r.loaded r.targets cursor (Nat.le_refl _)
  rw [if_pos rfl] at done
  obtain ⟨t,ret,abi,mem⟩ := return_run r.loaded r.targets done.toControl done.pc
  refine ⟨t,⟨path.append ret,joined (testTraceSafe r.loaded) (returnTraceSafe r.loaded)⟩,abi,?_⟩
  unfold arena
  rw [mem]
  exact view

end Quic.RecordGone.X86_64