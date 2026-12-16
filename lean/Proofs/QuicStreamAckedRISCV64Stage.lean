import Proofs.QuicStreamAckedRISCV64Over
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

noncomputable def stageLog (p : Buffers) (q : Request) (f : Address) (xs : List Interval) :=
  localLog (argsTrace p) ++ (attemptLog p q false xs ++
    (localLog (decisionTrace p) ++ if (plan xs ⟨q.incoming,6⟩).1 = 1
    then overLog p q f xs else []))

theorem stage_run (e : Loaded l a) (env : InsertEnv a d) (h : Marked a s)
    (marked : mark (arena a a.initial) (input a) = m)
    (eq : pending (input a).stream (arena a a.initial) = xs) {f : Address}
    (atF : frontier (input a).stream (arena a a.initial) = f) :
    ∃ t, Route a d (stageLog (buffers a) (input a) f xs) s t ∧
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
  obtain ⟨u,args,arranged,view⟩ := args_run e h
  rw [marked] at view
  have first : Route a d _ s u := .straight args (argsSafe e.geometry)
  obtain ⟨v,call,back,out⟩ := attempt_run e env false arranged view list wf size
  obtain ⟨w,step,checked,same⟩ := decision_run e back
  have check : Route a d _ v w := .straight step (decisionSafe e.geometry)
  simp only [one_iff] at checked
  rw [← same] at out
  unfold stageLog
  by_cases full : (plan xs ⟨(input a).incoming,6⟩).1 = 1
  · rw [if_pos full] at checked
    rw [no_change list full] at out
    rw [if_pos full]
    obtain ⟨t,path,result⟩ := over_run e env checked out list wf size full front
    exact ⟨t,first.append (call.append (check.append path)),result⟩
  · rw [if_neg full] at checked
    unfold prepare
    rw [list,if_neg full,if_neg full,List.append_nil]
    exact ⟨w,first.append (call.append check),staged_none checked out⟩

end Quic.StreamAcked.RISCV64
