import Proofs.QuicDetectLossQuiet
import Proofs.QuicDetectLossARM64Skip
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

def toRing (a : Invocation os) :=
  afterSpace a ++ (timingTrace a ++ (initTrace (buffers a) ++ sizeTrace (buffers a) (connection a)))

def quietTrace (p : Buffers) := skipCCTrace p ++ (skipPCTrace p ++ successTrace p)

theorem through_size (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ack : a.input.x.largestAcked ≠ none)
    {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (toRing a) v t ∧
      Initialized a t (if a.input.x.occupied = [] then 540 else 188) := by
  obtain ⟨u,v,w,first,entered,child,rest,h⟩ := through_ack e valid z
  rw [if_neg ack] at h
  obtain ⟨y,timing,bound⟩ := timing_run e valid h
  obtain ⟨q,setup,ready⟩ := init_run e bound
  obtain ⟨t,test,state⟩ := size_run e valid ready
  exact ⟨u,v,t,first,entered,child,rest.append (timing.append (setup.append test)),state⟩

theorem empty_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ack : a.input.x.largestAcked ≠ none)
    (empty : a.input.x.occupied = []) {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (toRing a ++ quietTrace (buffers a)) v t ∧ Returned a t ∧
      Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  obtain ⟨u,v,w,first,entered,child,rest,h⟩ := through_size e valid ack z
  rw [if_pos empty] at h
  obtain ⟨y,cc,cy,pc,mem⟩ := skipCC e h.toControl h.pc h.latest
  obtain ⟨q,pcg,cq,next,eq⟩ := skipPC e cy pc (by rw [mem];exact h.seeds.span)
  obtain ⟨t,ret,done,same⟩ := success_run e valid cq next
  refine ⟨u,v,t,first,entered,child,rest.append (cc.append (pcg.append ret)),done,
    empty_post (a := a.input) valid ack empty ?_⟩
  unfold arena
  rw [same,eq,mem]
  exact h.view

end Quic.DetectLoss.Machine.ARM64
