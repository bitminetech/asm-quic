import Proofs.QuicStreamAckedARM64LinkMem
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

structure Launched (a : Invocation os) (k : Site) (s : State) : Prop where
  pc : s.pc = childEntry (buffers a) k
  running : s.status = .Running
  sp : s.sp = frame (buffers a)
  link : reg s 30 = linkPC (buffers a) k
  fixed : Fixed a s
  saved : Saved (buffers a) a.initial (key a) s.mem
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

structure Inserting (a : Invocation os) (b : Bool) (s : State) (r : Interval) : Prop
    extends Launched a (addSite b) s where
  state : reg s 19 = (buffers a).state
  ptr : reg s 20 = streamPtr a
  start : reg s 21 = r.start
  stop : reg s 22 = r.stop
  listArg : reg s 0 = streamPtr a + 200
  reqArg : reg s 1 = (buffers a).arg os.profile
  packet : Packed (buffers a) s.mem (input a).incoming 6

theorem launch_site (e : Loaded l a) (h : Control a s)
    (k : Site) (pc : Located a s (callOffset k)) :
    let t := launch (buffers a) k s
    Steps (buffers a).entry [callEvent (buffers a) k] s t ∧ Launched a k t ∧
      View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  refine ⟨launch_run e h k pc,⟨rfl,h.running,h.sp,rfl,?_,h.saved,h.writes⟩,fun _ _ => rfl⟩
  refine ⟨h.fixed.1,?_⟩
  intro j hi n19 n20 n21 n22 n23 n24 n29 n30
  change (s.regs.write 30 (linkPC p k)).read j = _
  rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
  simp [RegFile.read,RegFile.write,n30]

theorem launch_insert (e : Loaded l a)
    (b : Bool) {r : Interval} (h : AddArgs a s (callOffset (addSite b)) r) :
    let t := launch (buffers a) (addSite b) s
    Steps (buffers a).entry [callEvent (buffers a) (addSite b)] s t ∧ Inserting a b t r ∧
      View (buffers a) (arena a t) (arena a s) := by
  obtain ⟨run,entered,view⟩ := launch_site e h.toControl _ h.pc
  refine ⟨run,⟨entered,h.state,h.ptr,h.start,h.stop,h.listArg,?_,h.packet⟩,view⟩
  rw [arg_eq]
  exact h.reqArg

end Quic.StreamAcked.ARM64
