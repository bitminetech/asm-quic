import Proofs.QuicDetectLossX86AckCheck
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

def successTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 685,2,[]⟩,⟨addr p.entry 687,2,[]⟩] ++ returnTrace p

theorem success_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (h : Control a s) (pc : s.rip = addr (buffers a).entry 685) :
    ∃ t, Steps (buffers a).entry (successTrace (buffers a)) s t ∧ Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 685
  let v := scalar p.entry u 687
  have path :=
    scalarStep (s := s) 685 (by decide) image pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 685 ≠ 708) h))
      (scalarStep (s := u) 687 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 687 ≠ 708) h)) (.stop v))
  have cv : Control a v := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨t,ret,done,same⟩ := return_run e targets cv rfl (by rw [status,if_pos valid];rfl)
  exact ⟨t,path.append ret,done,same⟩

def beforeSpace (p : Buffers) := startTrace p ++ (spaceSetup p ++ [callEvent p .space])
def afterSpace (a : Invocation os) :=
  let p := buffers a
  clearTrace p (spacePtr a) ++ (readTrace p (spacePtr a) ++ checkTrace p)

theorem through_ack (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (afterSpace a) v t ∧
      AckState a t (if a.input.x.largestAcked = none then 685 else 101) := by
  obtain ⟨s,beginning,h⟩ := start e targets
  rw [if_neg (Nat.not_lt.mpr valid)] at h
  obtain ⟨u,call,entered⟩ := space_start e valid targets h
  obtain ⟨es,v,run⟩ := entered.total e z
  obtain ⟨ev,events,_,_⟩ := run.evidence e entered
  subst es
  obtain ⟨m,reset,done⟩ := clear_run e targets (ev.found e entered)
  obtain ⟨w,rd,state⟩ := ack_read e targets done
  obtain ⟨t,test,checked⟩ := ack_check e targets valid state
  exact ⟨u,v,t,beginning.append call,entered,run,reset.append (rd.append test),checked⟩

theorem no_ack_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (noAck : a.input.x.largestAcked = none)
    {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (afterSpace a ++ successTrace (buffers a)) v t ∧ Returned a t ∧
      Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  obtain ⟨u,v,w,first,entered,child,rest,h⟩ := through_ack e targets valid z
  rw [if_pos noAck] at h
  obtain ⟨t,ret,done,same⟩ := success_run e targets valid h.toControl h.pc
  refine ⟨u,v,t,first,entered,child,rest.append ret,done,cleared_post a.input valid noAck ?_⟩
  unfold arena
  rw [same]
  exact h.view

end Quic.DetectLoss.Machine.X86_64
