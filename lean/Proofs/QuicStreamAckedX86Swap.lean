import Proofs.QuicStreamAckedSix
import Proofs.QuicStreamAckedX86Attempt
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
set_option maxHeartbeats 950000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

def Staged (a : Invocation os) (t : Cpu) (out : Bytes × Option Interval) :=
  Checkpoint a t (out.2.getD (input a).incoming) (if out.2.isSome then 156 else 195) ∧
    View (buffers a) (arena a t) out.1

theorem staged_some (h : Checkpoint a t r 156) (view : View (buffers a) (arena a t) m) :
    Staged a t (m,some r) := ⟨h,view⟩

theorem staged_none (h : Checkpoint a t (input a).incoming 195)
    (view : View (buffers a) (arena a t) m) : Staged a t (m,none) := ⟨h,view⟩

noncomputable def swapLog (os : OS) (p : Buffers) (q : Request) (xs : List Interval) :=
  localLog (lastTrace p q.stream) ++
    if q.incoming.start < (sixth xs).start then
      localLog (replaceTrace p q.stream) ++ attemptLog os p q true (xs.take 5)
    else []

theorem swap_run (e : Loaded l a) (targets : Targets (buffers a)) (env : InsertEnv a d)
    (h : Checkpoint a s (input a).incoming 126) (view : View (buffers a) (arena a s) m)
    (eq : pending (input a).stream m = xs) (wf : wellFormed xs) (size : xs.length ≤ 6)
    (full : (plan xs ⟨(input a).incoming,6⟩).1 = 1)
    (late : ¬ (input a).incoming.start ≤ frontier (input a).stream m) :
    ∃ t, Route a d (swapLog os (buffers a) (input a) xs) s t ∧
      Staged a t (prepare m (input a).stream (input a).incoming) := by
  have valid : (input a).incoming.start ≤ (input a).incoming.stop :=
    incoming_valid (q := input a) a.input.valid
  obtain ⟨slot,active,order,cap⟩ := six_facts eq wf size valid full
  obtain ⟨low,high⟩ := view.last_pair (slot_fit a) slot
  obtain ⟨u,step,checked,same,start⟩ := last_run e targets h low
  have first : Route a d _ s u := .straight step (lastSafe e.geometry (slot_fit a))
  have v : View (buffers a) (arena a u) m := by rw [same];exact view
  unfold swapLog prepare
  rw [eq,if_pos full,if_neg late]
  dsimp only
  rw [slot]
  by_cases before : (input a).incoming.start < (sixth xs).start
  · rw [if_pos before] at checked
    rw [if_pos before,if_pos before]
    have stop := (v.last_pair (slot_fit a) slot).2
    obtain ⟨w,cutStep,args,result⟩ := replace_run (last := sixth xs) e targets checked start stop
    have cutPath : Route a d _ u w := .straight cutStep (replaceSafe e.geometry (slot_fit a))
    have kept : View (buffers a) (arena a w) (truncate m (input a).stream) := by
      rw [result]; exact v.truncated _
    obtain ⟨t,call,back,out⟩ := attempt_run e targets env true args kept active order cap
    have point : Checkpoint a t (sixth xs) 156 :=
      ⟨back.toWorking,back.pc,back.packet⟩
    exact ⟨t,first.append (cutPath.append call),staged_some point out⟩
  · rw [if_neg before] at checked
    rw [if_neg before,if_neg before,List.append_nil]
    exact ⟨u,first,staged_some checked v⟩

end Quic.StreamAcked.X86_64
