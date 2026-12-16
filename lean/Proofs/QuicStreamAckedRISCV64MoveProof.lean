import Expected.QuicStreamAckedRISCV64MoveRun
import Proofs.QuicStreamAckedRISCV64Immune
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

variable {es : List Event}
variable {i : StreamAdvance.Registered.Input (bytes a s) (moveArgs a eng b s)}

def visibleMotion (pub : Public) (b : Bool) (es : List Event) : Prop :=
  StreamAdvance.RISCV64.FullLog .linuxRV (pub.advance (moveLayout pub.buffers .linuxRV b)) es

theorem Moving.motion (h : Moving a b s r) (e : Loaded l a)
    (ci : ChildInput a.input i)
    (ready : StreamAdvance.RISCV64.Ready (d.load (moveSite b)) (mover a eng b s i))
    (done : StreamAdvance.RISCV64.Completed (d.load (moveSite b)) (mover a eng b s i) es t) :
    MoveRun a eng b s i es t ∧ visibleMotion (publicKey a.input) b es ∧
      Advanced a.input (arena a t) := by
  have lay := h.layout e eng
  have log : StreamAdvance.RISCV64.FullLog .linuxRV (StreamAdvance.Registered.publicKey i) es := done.log
  have bound := StreamAdvance.RISCV64.inputBound (a := i) log
  rw [ci.offsets] at bound
  have calls := advanceEqual.calleePreconditions
  refine ⟨⟨lay,ready,done.path,done.abi,calls _ _ _ _ ready done.path,done.scope,
    bound,StreamAdvance.RISCV64.no_external ready done.path⟩,?_,?_⟩
  · rw [ci.key,lay] at log
    exact log
  · have result : StreamAdvance.Outcome i.heap
        (StreamAdvance.Registered.offsetWord (bytes a s) (moveArgs a eng b s))
        i.offsets (StreamAdvance.Registered.stateBytes (bytes a t) (moveArgs a eng b s)) :=
      done.result
    have out := ci.result result
    have same : StreamAdvance.Registered.stateBytes (bytes a t) (moveArgs a eng b s) = arena a t := by
      unfold StreamAdvance.Registered.stateBytes arena stateBytes
      rw [ci.state];rfl
    rw [same] at out
    exact out

theorem Moving.keep (h : Moving a b s r) (e : Loaded l a)
    (done : StreamAdvance.RISCV64.Completed (d.load (moveSite b)) (mover a eng b s i) es t) :
    MemoryFrame (borrowed .linuxRV (buffers a)) (bytes a s) (bytes a t) := by
  intro v away
  have ok : StreamAdvance.Registered.untouched .linuxRV (moveArgs a eng b s) v := by
    rw [h.layout e]
    exact ⟨fun st => away (Or.inl st),fun sp => away (e.geometry.childWrite (b := b) sp)⟩
  exact done.outside v ok

end Quic.StreamAcked.RISCV64
