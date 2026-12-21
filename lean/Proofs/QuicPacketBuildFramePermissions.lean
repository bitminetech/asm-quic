import Proofs.QuicPacketBuildFrameLink

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
variable {p : Profile} {b : Buffers} {v r : Address} {targets : FrameTargets} {offset n : Nat}

theorem Geometry.framesWrites (g : Geometry p b)
    (hit : FramesOut.Registered.writes p (frameBuf p b offset r targets) v n) : writes p b v n := by
  rcases hit with ⟨z,hz,h⟩|packet|wire|out|stack
  · exact .inl ⟨z,List.mem_cons_of_mem _ hz,h⟩
  · exact .inr (.inl packet)
  · exact .inr (.inr (.inl wire))
  · exact .inr (.inr (.inr (subinside g.framesOut out)))
  · exact .inr (.inr (.inr (subinside (g.framesScratch (r := r) (targets := targets) (n := offset)) stack)))

theorem Geometry.framesReads (g : Geometry p b)
    (hit : FramesOut.Registered.reads p (frameBuf p b offset r targets) v n) : reads p b v n := by
  rcases hit with state|args|packet|stack
  · exact .inl state
  · exact .inr (.inr (.inr (subinside (Geometry.scratchStack p b) (subinside g.framesIn args))))
  · exact .inr (.inr (.inl packet))
  · exact .inr (.inr (.inr (subinside (Geometry.scratchStack p b)
      (subinside (g.framesStack (r := r) (targets := targets) (n := offset)) stack))))

theorem Geometry.framesWritable (g : Geometry p b)
    (hit : FramesOut.Registered.Writable p (frameBuf p b offset r targets) v) : Writable p b v := by
  rcases hit with ⟨z,hz,h⟩|packet|wire|out|stack
  · exact .inl ⟨z,List.mem_cons_of_mem _ hz,h⟩
  · exact .inr (.inl packet)
  · exact .inr (.inr (.inl wire))
  · exact .inr (.inr (.inr (submem g.framesOut out)))
  · exact .inr (.inr (.inr (submem (g.framesScratch (r := r) (targets := targets) (n := offset)) stack)))

theorem Geometry.framesReadable (g : Geometry p b)
    (hit : FramesOut.Registered.Readable p (frameBuf p b offset r targets) v) : Readable p b v := by
  rcases hit with state|args|packet|stack
  · exact .inl state
  · exact .inr (.inr (.inr (submem (Geometry.scratchStack p b) (submem g.framesIn args))))
  · exact .inr (.inr (.inl packet))
  · exact .inr (.inr (.inr (submem (Geometry.scratchStack p b)
      (submem (g.framesStack (r := r) (targets := targets) (n := offset)) stack))))

theorem Geometry.framesClean (g : Geometry p b)
    (safe : untouched p b v) :
    FramesOut.Registered.untouched p (frameBuf p b offset r targets) v :=
  ⟨fun z hz => safe.1 z (List.mem_cons_of_mem _ hz),safe.2.1,
    fun h => safe.2.2.1 h,
    fun h => safe.2.2.2 (submem g.framesOut h),
    fun h => safe.2.2.2 (submem (g.framesScratch (r := r) (targets := targets) (n := offset)) h)⟩

theorem Geometry.framesArgsFixed (g : Geometry p b)
    (arg : (frameBuf p b offset r targets).args.Contains v) :
    ¬ FramesOut.Registered.Writable p (frameBuf p b offset r targets) v := by
  have stk := submem (Geometry.scratchStack p b) (submem g.framesIn arg)
  rintro (⟨z,hz,h⟩|pkt|wire|out|localMem)
  · exact (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v
      (submem (g.changedInside (List.mem_cons_of_mem _ hz)) h) stk
  · exact g.recordStack _ pkt stk
  · exact g.wireStack _ wire stk
  · exact g.framesInOut (n := offset) (r := r) (targets := targets) _ arg out
  · exact g.framesLower (n := offset) (r := r) (targets := targets) (i := 0) (len := 24) (by decide)
      _ arg ⟨localMem.1,Nat.lt_of_lt_of_le localMem.2
        (Nat.add_le_add_left (Nat.le_add_right _ p.stack) _)⟩

end Quic.PacketBuild.Registered
