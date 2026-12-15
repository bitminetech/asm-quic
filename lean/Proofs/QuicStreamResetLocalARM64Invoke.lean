import Proofs.QuicStreamDropARM64
import Proofs.QuicStreamDropChild
import Proofs.QuicStreamResetLocalARM64Call
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalARM64Entry

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State} {p : Buffers}


variable {d : D.Links os.profile}

def childArgs (a : Invocation os) (s : State) :
    StreamDrop.Registered.Buffers :=
  ⟨a.callee.actualEntry,a.heapLoad.actualEntry,reg s 0, reg s 1, s.sp, reg s 30,(buffers a).extent⟩

def childCall (a : Invocation os) (s : State)
    (input : D.Input (bytes s.mem) (childArgs a s)) : StreamDrop.ARM64.Invocation os :=
  ⟨s,a.callee,a.heapLoad,(buffers a).extent,input⟩

theorem childCoordinates (e : Loaded l a) (atD : AtDrop a s) :
    childArgs a s = (buffers a).drop os.profile := by
  have ret := (e.link.targets e.incoming.1).2
  unfold childArgs
  rw [atD.ctl.state,atD.ctl.offset,atD.link,atD.ctl.sp,ret,← e.link.drop,← e.link.release]
  rfl

theorem aligned (e : Loaded l a) : (buffers a).frame.toNat % 16 = 0 := by
  rw [e.geometry.frameMod,← e.sp]
  exact e.stackAligned

theorem establish (e : Loaded l a) (access : Access a d) (atD : AtDrop a s)
    (input : D.Input (bytes s.mem) (childArgs a s)) :
    StreamDrop.ARM64.Ready a.callee (childCall a s input) := by
  let p := buffers a
  let q := p.drop os.profile
  let c := childCall a s input
  have g : Geometry os.profile p := e.geometry
  have coords : StreamDrop.ARM64.buffers c = q := childCoordinates e atD
  have memory := atD.ctl.memory
  have same := memory.outside
  obtain ⟨incoming,setup⟩ := Site.transfer e.geometry access.site same
  have dispatch := transferDispatch e.geometry access.dispatch same
  have receiver : d.receiver.actualEntry = (p.receiver os.profile).entry :=
    (access.dispatch.resolved.targets e.link.drop access.site.1).1
  have dropSafe : ∀ i < (q.code os.profile).size, ¬ allowed p (a.callee.actualEntry + BitVec.ofNat 64 i) := by
    intro i hi
    rw [← e.link.drop]
    exact g.imageSafe (r := (q.code os.profile)) (by simp [q,images]) _ (within g.child.codeValid hi)
  have heapSafe : ∀ i < (q.callee os.profile).size, ¬ allowed p (a.heapLoad.actualEntry + BitVec.ofNat 64 i) := by
    intro i hi
    rw [← e.link.release]
    exact g.imageSafe (r := (q.callee os.profile)) (by simp [q,images]) _ (within g.child.heapCodeValid hi)
  have rxSafe : ∀ i < ((p.receiver os.profile).code os.profile).size,
      ¬ allowed p (d.receiver.actualEntry + BitVec.ofNat 64 i) := by
    intro i hi
    rw [receiver]
    exact g.imageSafe (r := ((p.receiver os.profile).code os.profile)) (by simp [images]) _
      (within g.room.child.codeValid hi)
  change StreamDrop.ARM64.Ready a.callee c
  refine ⟨?_,⟨d,?_⟩,?_⟩
  · refine ⟨rfl,atD.pc,atD.ctl.live,e.link.linked,?_,atD.link,?_,?_,?_,?_,?_,?_⟩
    · rw [coords]; exact incoming
    · apply memory.wrapper access.wrapperImage
      intro i hi; apply dropSafe; cases os <;> exact hi
    · apply memory.callee access.calleeImage
      intro i hi; apply heapSafe; cases os <;> exact hi
    · rw [coords]; exact g.child
    · change s.sp.toNat % 16 = 0
      rw [atD.ctl.sp]; exact aligned e
    · intro v n h; rw [coords] at h
      exact memory.readable _ _ (access.readable v n h)
    · intro v n h; rw [coords] at h
      change s.mem.canWrite v n = true
      rw [memory.writeable]; exact access.writable v n h
  · refine ⟨?_,?_,?_,?_⟩
    · rw [coords]; exact dispatch
    · have f : StreamDropRx.ARM64.MemoryFrame (allowed p) a.initial.mem s.mem :=
        ⟨memory.outside,memory.perm,memory.readable⟩
      apply f.wrapper access.rxReceiverCode
      intro i hi; apply rxSafe; cases os <;> exact hi
    · intro v n h; rw [coords] at h
      exact memory.readable _ _ (access.rxReadable v n h)
    · intro v n h; rw [coords] at h
      change s.mem.canWrite v n = true
      rw [memory.writeable]; exact access.rxWritable v n h
  · rw [coords]; exact setup

end Quic.StreamResetLocal.ARM64
