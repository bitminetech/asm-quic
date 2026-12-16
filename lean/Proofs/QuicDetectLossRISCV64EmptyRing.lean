import Proofs.QuicDetectLossQuiet
import Proofs.QuicDetectLossRISCV64Skip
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def toRing (a : Invocation) :=
  afterSpace a ++ (timingTrace a ++ (initTrace (buffers a) ++ sizeTrace (buffers a) (connection a)))

def quietTrace (p : Buffers) := skipCCTrace p ++ (skipPCTrace p ++ successTrace p)

theorem through_size (e : Loaded l a) (present : Scratch a.initial)
    (valid : a.input.x.space ≤ 2) (ack : a.input.x.largestAcked ≠ none)
    {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun a (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (toRing a) v t ∧
      Initialized a t (if a.input.x.occupied = [] then 448 else 160) := by
  obtain ⟨u,v,w,first,entered,child,rest,h⟩ := through_ack e present valid z
  rw [if_neg ack] at h
  obtain ⟨y,timing,bound⟩ := timing_run e valid h
  obtain ⟨q,setup,ready⟩ := init_run e bound
  obtain ⟨t,test,state⟩ := size_run e valid ready
  exact ⟨u,v,t,first,entered,child,rest.append (timing.append (setup.append test)),state⟩

theorem empty_run (e : Loaded l a) (present : Scratch a.initial)
    (valid : a.input.x.space ≤ 2) (ack : a.input.x.largestAcked ≠ none)
    (empty : a.input.x.occupied = []) {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun a (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (toRing a ++ quietTrace (buffers a)) v t ∧ Returned a t ∧
      Effect (buffers a).extent a.input.c a.input.x (arena a a.initial) (arena a t) := by
  obtain ⟨u,v,w,first,entered,child,rest,h⟩ := through_size e present valid ack z
  rw [if_pos empty] at h
  obtain ⟨y,cc,cy,pc,mem⟩ := skipCC e h.toControl h.pc h.latest
  obtain ⟨q,pcg,cq,next,eq⟩ := skipPC e cy pc (by rw [mem];exact h.seeds.span)
  obtain ⟨t,ret,done,same⟩ := success_run e valid cq next
  refine ⟨u,v,t,first,entered,child,rest.append (cc.append (pcg.append ret)),done,
    empty_post (a := a.input) valid ack empty ?_⟩
  unfold arena
  rw [same,eq,mem]
  exact h.view

end Quic.DetectLoss.Machine.RISCV64
