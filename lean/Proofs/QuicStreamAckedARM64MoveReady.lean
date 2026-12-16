import Proofs.QuicStreamAckedARM64GrantMove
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

theorem Moving.ready (h : Moving a b s r) (e : Loaded l a)
    (ins : InsertEnv a d) (env : MoveEnv a eng)
    (i : StreamAdvance.Registered.Input (bytes s.mem) (moveArgs a eng b s)) :
    StreamAdvance.ARM64.Ready (d.load (moveSite b)) (mover a eng b s i) := by
  have bound := bound_calls e d
  have dst := destination bound (moveSite b)
  have ret := continuation_eq bound (moveSite b)
  have geom : StreamAdvance.Registered.Geometry os.profile (moveArgs a eng b s) := by
    rw [h.layout e]
    exact e.geometry.motion (by cases os <;> exact e.stackAligned) bound eng b
  obtain ⟨inc,setup⟩ := bound.move_binding e.geometry b (h.wrapper e ins)
  rw [← h.layout e eng] at inc setup
  have align : (moveArgs a eng b s).sp.toNat % 16 = 0 := by
    rw [h.layout e]
    have eq := e.geometry.child_align (by cases os <;> exact e.stackAligned)
    cases os <;> exact eq
  refine ⟨?_,⟨eng.remove,h.services e env i⟩,setup⟩
  refine ⟨rfl,h.pc.trans dst.symm,h.running,eng.release b,inc,h.link.trans ret.symm,
    h.bodyCode e env,h.heapCode e env,geom,align,h.readable e eng,h.writable e eng⟩

end Quic.StreamAcked.ARM64
