import Proofs.QuicStreamAckedX86Over
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

noncomputable def stageLog (os : OS) (p : Buffers) (q : Request) (f : Address) (xs : List Interval) :=
  localLog (argsTrace p) ++ (attemptLog os p q false xs ++
    (localLog (decisionTrace p) ++ if (plan xs ⟨q.incoming,6⟩).1 = 1
    then overLog os p q f xs else []))

theorem stage_run (e : Loaded l a) (targets : Targets (buffers a)) (env : InsertEnv a d) (h : Marked a s)
    (marked : mark (arena a a.initial) (input a) = m)
    (eq : pending (input a).stream (arena a a.initial) = xs) {f : Address}
    (atF : frontier (input a).stream (arena a a.initial) = f) :
    ∃ t, Route a d (stageLog os (buffers a) (input a) f xs) s t ∧
      Staged a t (prepare m (input a).stream (input a).incoming) := by
  have canonical : Canonical (frontier (input a).stream (arena a a.initial))
      (pending (input a).stream (arena a a.initial)) := a.input.valid.2.2.1
  rw [eq] at canonical
  obtain ⟨wf,size,_⟩ := canonical
  have count := size
  rw [← eq,Quic.StreamAdvance.size_pending] at count
  obtain ⟨_,front,list⟩ := mark_facts (input a) (arena a a.initial) count
  rw [marked,atF] at front
  rw [marked,eq] at list
  obtain ⟨u,args,arranged,view⟩ := args_run e targets h
  rw [marked] at view
  have first : Route a d _ s u := .straight args (argsSafe e.geometry)
  obtain ⟨v,call,back,out⟩ := attempt_run e targets env false arranged view list wf size
  obtain ⟨w,step,checked,same⟩ := decision_run e targets back
  have check : Route a d _ v w := .straight step (decisionSafe e.geometry)
  simp only [one_iff] at checked
  rw [← same] at out
  unfold stageLog
  by_cases full : (plan xs ⟨(input a).incoming,6⟩).1 = 1
  · rw [if_pos full] at checked
    rw [no_change list full] at out
    rw [if_pos full]
    obtain ⟨t,path,result⟩ := over_run e targets env checked out list wf size full front
    exact ⟨t,first.append (call.append (check.append path)),result⟩
  · rw [if_neg full] at checked
    unfold prepare
    rw [list,if_neg full,if_neg full,List.append_nil]
    exact ⟨w,first.append (call.append check),staged_none checked out⟩

end Quic.StreamAcked.X86_64
