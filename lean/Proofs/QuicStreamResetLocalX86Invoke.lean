import Proofs.QuicStreamDropX86
import Proofs.QuicStreamDropChild
import Proofs.QuicStreamResetLocalX86Call
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalX86Entry

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.HeapFree.X86_64 (ambient preserved)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {p : Buffers}


variable {d : D.Links os.profile}

def childArgs (a : Invocation os) (s : Cpu) :
    StreamDrop.Registered.Buffers :=
  ⟨a.callee.actualEntry,a.heapLoad.actualEntry,s.regs.rdi, s.regs.rsi, s.regs.rsp, s.mem.readSize .q s.regs.rsp,(buffers a).extent⟩

def childCall (a : Invocation os) (s : Cpu)
    (input : D.Input (bytes s.mem) (childArgs a s)) : StreamDrop.X86_64.Invocation os :=
  ⟨s,a.callee,a.heapLoad,(buffers a).extent,a.readable,a.writable,a.executable,input⟩

theorem childCoordinates (e : Loaded l a) (atD : AtDrop a s) :
    childArgs a s = (buffers a).drop os.profile := by
  have ret := (e.link.targets e.incoming.1).2
  unfold childArgs
  rw [atD.state,atD.offset,atD.link,atD.sp,ret,← e.link.drop,← e.link.release]
  rfl

theorem aligned (e : Loaded l a) : (buffers a).frame.toNat % 16 = 8 := by
  rw [e.geometry.frameMod,← e.sp]
  exact e.stackAligned

theorem establish (e : Loaded l a) (access : Access a d) (atD : AtDrop a s)
    (input : D.Input (bytes s.mem) (childArgs a s)) :
    StreamDrop.X86_64.Ready a.callee (childCall a s input) := by
  let p := buffers a
  let q := p.drop os.profile
  let c := childCall a s input
  have g : Geometry os.profile p := e.geometry
  have coords : StreamDrop.X86_64.buffers c = q := childCoordinates e atD
  have memory := atD.memory
  have same := memory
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
  change StreamDrop.X86_64.Ready a.callee c
  refine ⟨?_,⟨d,?_⟩,?_⟩
  · refine ⟨rfl,atD.pc,atD.live,e.link.linked,?_,?_,?_,?_,?_,?_,?_,?_,
      access.canonicalReceive,?_,?_,?_⟩
    · rw [coords]; exact incoming
    · exact atD.link
    · apply memory.image access.wrapperImage
      intro i hi; apply dropSafe; cases os <;> exact hi
    · intro i hi
      exact (memory _ (heapSafe i (by cases os <;> exact hi))).trans (access.calleeImage i hi)
    · rw [coords]; exact g.child
    · change s.regs.rsp.toNat % 16 = 8
      rw [atD.sp]; exact aligned e
    · exact (congrArg Prod.fst atD.env).trans e.directionClear
    · intro v h; rw [coords] at h; exact access.codeExecutable v h
    · rw [(e.link.targets e.incoming.1).2]
      have h := codePC e 62 (by decide)
      cases os <;> exact h
    · intro v h; rw [coords] at h; exact access.readable v h
    · intro v h; rw [coords] at h; exact access.writable v h
  · refine ⟨?_,?_,?_,access.rxCanonicalReturn,?_,?_⟩
    · rw [coords]; exact dispatch
    · apply memory.image access.rxReceiverCode
      intro i hi; apply rxSafe; cases os <;> exact hi
    · intro v h; rw [coords] at h; exact access.rxCodeExecutable v h
    · intro v h; rw [coords] at h; exact access.rxReadable v h
    · intro v h; rw [coords] at h; exact access.rxWritable v h
  · rw [coords]; exact setup

end Quic.StreamResetLocal.X86_64
