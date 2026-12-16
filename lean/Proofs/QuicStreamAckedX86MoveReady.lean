import Proofs.QuicStreamAckedX86GrantMove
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

theorem Moving.ready (h : Moving a b s r) (e : Loaded l a)
    (env : MoveEnv a eng)
    (i : StreamAdvance.Registered.Input (bytes s.mem) (moveArgs a eng b s)) :
    StreamAdvance.X86_64.Ready (d.load (moveSite b)) (mover a eng b s i) := by
  have bound := bound_calls e d
  have dst := destination bound (moveSite b)
  have ret := continuation_eq bound (moveSite b)
  have geom : StreamAdvance.Registered.Geometry os.profile (moveArgs a eng b s) := by
    rw [h.layout e]
    exact e.geometry.motion (by cases os <;> exact e.stackAligned) bound eng b
  obtain ⟨inc,setup⟩ := bound.move_binding e.geometry b (h.wrapper e)
  rw [← h.layout e eng] at inc setup
  have align : (moveArgs a eng b s).sp.toNat % 16 = 8 := by
    rw [h.layout e]
    have eq := e.geometry.child_align (by cases os <;> exact e.stackAligned)
    cases os <;> exact eq
  refine ⟨?_,⟨eng.remove,h.services e env i⟩,setup⟩
  refine ⟨rfl,h.pc.trans dst.symm,h.running,eng.release b,inc,h.link.trans ret.symm,
    h.bodyCode e env,h.heapCode e env,geom,align,?_,?_,?_,?_,h.readable e eng,h.writable e eng⟩
  · exact (congrArg Prod.fst h.fixed.1).trans e.directionClear
  · intro v hit
    change ((moveArgs a eng b s).code os.profile).Contains v ∨
      ((moveArgs a eng b s).callee os.profile).Contains v at hit
    rw [h.layout e] at hit
    exact env.executable b v (hit.imp id Or.inl)
  · intro v hit
    change ((moveArgs a eng b s).removal os.profile).Contains v at hit
    rw [h.layout e] at hit
    exact env.executable b v (Or.inr (Or.inr hit))
  · exact (e.codeExecutable _ (bound.within _)).2

end Quic.StreamAcked.X86_64
