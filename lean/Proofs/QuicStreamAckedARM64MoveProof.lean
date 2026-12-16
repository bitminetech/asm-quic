import Expected.QuicStreamAckedARM64MoveRun
import Proofs.QuicStreamAckedARM64Immune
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

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

variable {es : List Event}
variable {i : StreamAdvance.Registered.Input (bytes s.mem) (moveArgs a eng b s)}

def visibleMotion (pub : Public) (os : OS) (b : Bool) (es : List Event) : Prop :=
  StreamAdvance.ARM64.FullLog os.profile (pub.advance (moveLayout pub.buffers os.profile b)) es

theorem Moving.motion (h : Moving a b s r) (e : Loaded l a)
    (ci : ChildInput a.input i)
    (ready : StreamAdvance.ARM64.Ready (d.load (moveSite b)) (mover a eng b s i))
    (done : StreamAdvance.ARM64.Completed (d.load (moveSite b)) (mover a eng b s i) es t) :
    MoveRun a eng b s i es t ∧ visibleMotion (publicKey a.input) os b es ∧
      Advanced a.input (arena a t) := by
  have lay := h.layout e eng
  have log : StreamAdvance.ARM64.FullLog os.profile (StreamAdvance.Registered.publicKey i) es := done.log
  have bound := StreamAdvance.ARM64.inputBound (a := i) log
  rw [ci.offsets] at bound
  have calls := (advanceEqual os).calleePreconditions
  refine ⟨⟨lay,ready,done.path,done.abi,calls _ _ _ _ ready done.path,done.scope,
    bound,StreamAdvance.ARM64.no_external ready done.path⟩,?_,?_⟩
  · rw [ci.key,lay] at log
    exact log
  · have result : StreamAdvance.Outcome i.heap
        (StreamAdvance.Registered.offsetWord (bytes s.mem) (moveArgs a eng b s))
        i.offsets (StreamAdvance.Registered.stateBytes (bytes t.mem) (moveArgs a eng b s)) :=
      done.result
    have out := ci.result result
    have same : StreamAdvance.Registered.stateBytes (bytes t.mem) (moveArgs a eng b s) = arena a t := by
      unfold StreamAdvance.Registered.stateBytes arena stateBytes
      rw [ci.state];rfl
    rw [same] at out
    exact out

theorem Moving.keep (h : Moving a b s r) (e : Loaded l a)
    (_done : StreamAdvance.ARM64.Completed (d.load (moveSite b)) (mover a eng b s i) es t)
    (mem : MemoryFrame (StreamAdvance.ARM64.allowed os (moveArgs a eng b s)) s.mem t.mem) :
    MemoryFrame (borrowed os.profile (buffers a)) s.mem t.mem := by
  rw [h.layout e] at mem
  apply mem.weaken
  intro v hit
  rcases hit with st|sp
  · exact Or.inl st
  · exact e.geometry.childWrite (b := b) sp

end Quic.StreamAcked.ARM64
