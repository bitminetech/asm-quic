import Expected.QuicStreamAckedX86MoveRun
import Proofs.QuicStreamAckedX86Immune
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

variable {es : List Event}
variable {i : StreamAdvance.Registered.Input (bytes s.mem) (moveArgs a eng b s)}

def visibleMotion (pub : Public) (os : OS) (b : Bool) (es : List Event) : Prop :=
  StreamAdvance.X86_64.FullLog os.profile (pub.advance (moveLayout pub.buffers os.profile b)) es

theorem Moving.motion (h : Moving a b s r) (e : Loaded l a)
    (ci : ChildInput a.input i)
    (ready : StreamAdvance.X86_64.Ready (d.load (moveSite b)) (mover a eng b s i))
    (done : StreamAdvance.X86_64.Completed (d.load (moveSite b)) (mover a eng b s i) es t) :
    MoveRun a eng b s i es t ∧ visibleMotion (publicKey a.input) os b es ∧
      Advanced a.input (arena a t) := by
  have lay := h.layout e eng
  have log : StreamAdvance.X86_64.FullLog os.profile (StreamAdvance.Registered.publicKey i) es := done.log
  have bound := StreamAdvance.X86_64.inputBound (a := i) log
  rw [ci.offsets] at bound
  have calls := (advanceEqual os).calleePreconditions
  refine ⟨⟨lay,ready,done.path,done.abi,calls _ _ _ _ ready done.path,done.scope,
    bound,StreamAdvance.X86_64.no_external ready done.path⟩,?_,?_⟩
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
    (done : StreamAdvance.X86_64.Completed (d.load (moveSite b)) (mover a eng b s i) es t) :
    MemoryFrame (borrowed os.profile (buffers a)) s.mem t.mem := by
  intro v away
  have ok : StreamAdvance.Registered.untouched os.profile (moveArgs a eng b s) v := by
    rw [h.layout e]
    exact ⟨fun st => away (Or.inl st),fun sp => away (e.geometry.childWrite (b := b) sp)⟩
  have eq : bytes t.mem v.toNat = bytes s.mem v.toNat := done.outside v ok
  rw [bytes_address,bytes_address] at eq
  exact congrArg UInt8.toBitVec eq

end Quic.StreamAcked.X86_64
