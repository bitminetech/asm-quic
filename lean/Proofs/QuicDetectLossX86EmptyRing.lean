import Proofs.QuicDetectLossQuiet
import Proofs.QuicDetectLossX86Skip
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

def toRing (a : Invocation os) :=
  afterSpace a ++ (timingTrace a ++ (initTrace (buffers a) ++ sizeTrace (buffers a) (connection a)))

def quietTrace (p : Buffers) := skipCCTrace p ++ (skipPCTrace p ++ successTrace p)

theorem through_size (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (ack : a.input.x.largestAcked ≠ none)
    {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (toRing a) v t ∧
      Initialized a t (if a.input.x.occupied = [] then 636 else 250) := by
  obtain ⟨u,v,w,first,entered,child,rest,h⟩ := through_ack e targets valid z
  rw [if_neg ack] at h
  obtain ⟨y,timing,bound⟩ := timing_run e targets valid h
  obtain ⟨q,setup,ready⟩ := init_run e targets bound
  obtain ⟨t,test,state⟩ := size_run e targets valid ready
  exact ⟨u,v,t,first,entered,child,rest.append (timing.append (setup.append test)),state⟩

theorem empty_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (ack : a.input.x.largestAcked ≠ none)
    (empty : a.input.x.occupied = []) {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (toRing a ++ quietTrace (buffers a)) v t ∧ Returned a t ∧
      Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  obtain ⟨u,v,w,first,entered,child,rest,h⟩ := through_size e targets valid ack z
  rw [if_pos empty] at h
  obtain ⟨y,cc,cy,pc,mem⟩ := skipCC e targets h.toControl h.pc h.seeds.latest
  obtain ⟨q,pcg,cq,next,eq⟩ := skipPC e targets cy pc (by rw [mem];exact h.seeds.span)
  obtain ⟨t,ret,done,same⟩ := success_run e targets valid cq next
  refine ⟨u,v,t,first,entered,child,rest.append (cc.append (pcg.append ret)),done,
    empty_post (a := a.input) valid ack empty ?_⟩
  unfold arena
  rw [same,eq,mem]
  exact h.view

end Quic.DetectLoss.Machine.X86_64
