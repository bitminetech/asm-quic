import Proofs.QuicOnStreamFrameX86SegmentText

namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.StreamFree.Registered (subinside)

theorem segmentReady {m : Bytes} (e : Loaded load a) (lease : SegmentLease a)
    (o : Owned a.input) (k : Inserting a m s)
    (nz : (resolved a.input).offset ≠ 0) (small : a.input.size.stop < StreamRead.streamLimit)
    (ok : creditError a.input = 0#64) (take : Inserts o) (h : CheckedLimits a.input m) :
    Quic.SegmentAdd.X86_64.Loaded (segmentLoad os a.calls.segment)
      (segmentInvoke a s (segmentInput o)) := by
  have g := e.geometry
  have input := segmentAgrees g o nz small ok take h k.view k.frame.outside k.packed
  have geom := segmentGeometry g
  have loc := segmentLocated e.located e.link e.incoming.1
  have binding := k.linked e

  have reads : ∀ v, SegmentAdd.Registered.Readable os.profile (a.b.segment os.profile) v →
      a.readable v ∧ canonical v = true := by
    intro v live
    apply e.readable
    rcases live with inp|data|arena|stk
    · exact .inr (.inr (.inl (submem (argsArea g).1 inp)))
    · exact .inr (.inr (.inr (.inr data)))
    · exact .inr (.inl arena)
    · exact .inr (.inr (.inl (submem g.segmentRead stk)))
  have writes : ∀ v, SegmentAdd.Registered.Writable os.profile (a.b.segment os.profile) v →
      a.writable v ∧ canonical v = true := by
    intro v live
    apply e.writable
    rcases live with out|arena|stack
    · exact .inl (submem g.answerWords.1 out)
    · exact .inr (.inl arena)
    · exact .inr (.inr (submem g.innerScratch (submem g.segmentWrite stack)))
  have exec : ∀ v, SegmentAdd.Registered.Executable os.profile (a.b.segment os.profile) v →
      a.executable v ∧ canonical v = true := by
    rintro v ⟨r,h,live⟩
    exact e.executable v ⟨r,segmentImage h,live⟩
  have ret := (e.executable _ ⟨a.b.code os.profile,List.mem_cons_self,segmentInside g⟩).2
  have link := k.link
  rw [k.sp] at link
  have df := (congrArg Prod.fst k.ambient).trans e.direction
  cases os
  all_goals
    refine ⟨rfl,⟨e.link.alloc⟩,loc,geom,input,k.pc,k.live,k.sp,link,k.state,k.args,k.data,k.output,
      df,binding,?_,exec,ret,reads,writes⟩
    intro u f
    obtain ⟨wrapper,alloc⟩ := segmentText e lease k u f
    exact ⟨wrapper,alloc⟩

end Quic.OnStreamFrame.X86_64
