import Proofs.QuicFramesOutAppLink

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

variable {r : Address} {targets : ApplicationTargets}

variable {v : Address}

theorem Geometry.appWrites (g : Geometry p b)
    (room : b.start+q.app.wire.length ≤ 1184)
    (hit : AppFrames.Registered.writes p (appBuf p b q r targets) v n) : writes p b v n := by
  rcases hit with ⟨z,hz,h⟩|packet|wire|out|stack
  · exact .inl ⟨z,applicationChanges b q ⟨p,r,targets⟩ hz,h⟩
  · exact .inr (.inl packet)
  · exact .inr (.inr (.inl (subinside (g.appWire (r := r) (targets := targets) room) wire)))
  · exact .inr (.inr (.inr (.inr (subinside g.appOut out))))
  · exact .inr (.inr (.inr (.inr (subinside (g.appScratch (r := r) (targets := targets) (q := q)) stack))))

theorem Geometry.appReads (g : Geometry p b)
    (hit : AppFrames.Registered.reads p (appBuf p b q r targets) v n) : reads p b v n := by
  rcases hit with state|args|packet|stack
  · exact .inl state
  · exact .inr (.inr (.inr (subinside (Geometry.scratchStack p b) (subinside g.appIn args))))
  · exact .inr (.inr (.inl packet))
  · exact .inr (.inr (.inr (subinside (Geometry.scratchStack p b)
      (subinside (g.appStack (r := r) (targets := targets) (q := q)) stack))))

theorem Geometry.appWritable (g : Geometry p b)
    (room : b.start+q.app.wire.length ≤ 1184)
    (hit : AppFrames.Registered.Writable p (appBuf p b q r targets) v) : Writable p b v := by
  rcases hit with ⟨z,hz,h⟩|packet|wire|out|stack
  · exact .inl ⟨z,applicationChanges b q ⟨p,r,targets⟩ hz,h⟩
  · exact .inr (.inl packet)
  · exact .inr (.inr (.inl (submem (g.appWire (r := r) (targets := targets) room) wire)))
  · exact .inr (.inr (.inr (.inr (submem g.appOut out))))
  · exact .inr (.inr (.inr (.inr (submem (g.appScratch (r := r) (targets := targets) (q := q)) stack))))

theorem Geometry.appReadable (g : Geometry p b)
    (hit : AppFrames.Registered.Readable p (appBuf p b q r targets) v) : Readable p b v := by
  rcases hit with state|args|packet|stack
  · exact .inl state
  · exact .inr (.inr (.inr (submem (Geometry.scratchStack p b) (submem g.appIn args))))
  · exact .inr (.inr (.inl packet))
  · exact .inr (.inr (.inr (submem (Geometry.scratchStack p b)
      (submem (g.appStack (r := r) (targets := targets) (q := q)) stack))))

theorem Geometry.appClean (g : Geometry p b)
    (room : b.start+q.app.wire.length ≤ 1184) (safe : untouched p b v) :
    AppFrames.Registered.untouched p (appBuf p b q r targets) v :=
  ⟨fun z hz => safe.1 z (applicationChanges b q ⟨p,r,targets⟩ hz),safe.2.1,
    fun h => safe.2.2.1 (submem (g.appWire (r := r) (targets := targets) room) h),
    fun h => safe.2.2.2.2 (submem g.appOut h),
    fun h => safe.2.2.2.2 (submem (g.appScratch (r := r) (targets := targets) (q := q)) h)⟩

theorem Geometry.appArgsFixed (g : Geometry p b)
    (room : b.start+q.app.wire.length ≤ 1184)
    (arg : (appBuf p b q r targets).args.Contains v) :
    ¬ AppFrames.Registered.Writable p (appBuf p b q r targets) v := by
  have stk := submem (Geometry.scratchStack p b) (submem g.appIn arg)
  rintro (⟨z,hz,h⟩|pkt|wire|out|localMem)
  · exact (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v
      (submem (g.changedInside (applicationChanges b q ⟨p,r,targets⟩ hz)) h) stk
  · exact g.recordStack _ pkt stk
  · exact g.wireStack _ (submem (g.appWire (r := r) (targets := targets) room) wire) stk
  · exact g.appInOut (q := q) (r := r) (targets := targets) _ arg out
  · exact g.appLower (q := q) (r := r) (targets := targets) (i := 0) (n := 32) (by decide)
      _ arg ⟨localMem.1,Nat.lt_of_lt_of_le localMem.2
        (Nat.add_le_add_left (Nat.le_add_right _ p.stack) _)⟩

end Quic.FramesOut.Registered
