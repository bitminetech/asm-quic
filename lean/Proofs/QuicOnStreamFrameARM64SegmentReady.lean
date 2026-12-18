import Proofs.QuicOnStreamFrameARM64SegmentText

namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.StreamFree.Registered (subinside)

theorem segmentReady {m : Bytes} (e : Loaded load a) (lease : SegmentLease a)
    (o : Owned a.input) (k : Inserting a m s)
    (nz : (resolved a.input).offset ≠ 0) (small : a.input.size.stop < StreamRead.streamLimit)
    (ok : creditError a.input = 0#64) (take : Inserts o) (h : CheckedLimits a.input m) :
    Quic.SegmentAdd.ARM64.Loaded (segmentLoad os a.calls.segment)
      (segmentInvoke a s (segmentInput o)) := by
  have g := e.geometry
  have input := segmentAgrees g o nz small ok take h k.view k.frame.outside k.packed
  have geom := segmentGeometry g
  have loc := segmentLocated e.located e.link e.incoming.1
  have binding := k.linked e

  have reads : ∀ v n, inside (a.b.segment os.profile).input v n ∨
      inside (a.b.segment os.profile).source v n ∨ inside (a.b.segment os.profile).arena v n ∨
      inside ((a.b.segment os.profile).stack os.profile) v n → s.mem.canRead v n = true := by
    intro v n h
    rcases h with args|data|arena|stack
    · exact Framed.read e k.frame _ _ (.inr (.inr (.inl (subinside (argsArea g).1 args))))
    · exact MemoryFrame.readable k.frame _ _ (e.payload v n data)
    · exact Framed.read e k.frame _ _ (.inr (.inl arena))
    · exact Framed.read e k.frame _ _ (.inr (.inr (.inl (subinside g.segmentRead stack))))
  have writes : ∀ v n, inside (a.b.segment os.profile).result v n ∨
      inside (a.b.segment os.profile).arena v n ∨ inside ((a.b.segment os.profile).scratch os.profile) v n →
      s.mem.canWrite v n = true := by
    intro v n h
    apply Framed.write e k.frame
    rcases h with out|arena|stack
    · exact .inl (subinside g.answerWords.1 out)
    · exact .inr (.inl arena)
    · exact .inr (.inr (subinside g.innerScratch (subinside g.segmentWrite stack)))
  have exec : ∀ r ∈ (a.b.segment os.profile).images os.profile, ∀ v n, inside r v n →
      s.mem.canExec v n = true := by
    intro r hr v n live
    rw [MemoryFrame.executable k.frame]
    exact e.executable r (segmentImage hr) v n live
  cases os
  all_goals
    refine ⟨rfl,⟨e.link.alloc⟩,loc,geom,input,k.pc,k.live,k.sp,k.link,k.state,k.args,k.data,k.output,
      binding,?_,exec,reads,writes⟩
    intro u f p
    obtain ⟨wrapper,linked,alloc⟩ := segmentText e lease k u f p
    exact ⟨wrapper,linked,alloc⟩

end Quic.OnStreamFrame.ARM64
