import Proofs.QuicStreamAckedRISCV64GrantMove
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

theorem Moving.ready (h : Moving a b s r) (e : Loaded l a)
    (ins : InsertEnv a d) (env : MoveEnv a eng)
    {i : StreamAdvance.Registered.Input (bytes a s) (moveArgs a eng b s)} (ci : ChildInput a.input i) :
    StreamAdvance.RISCV64.Ready (d.load (moveSite b)) (mover a eng b s i) := by
  have bound := bound_calls e d
  have dst := destination bound (moveSite b)
  have ret := continuation_eq bound (moveSite b)
  have geom : StreamAdvance.Registered.Geometry .linuxRV (moveArgs a eng b s) := by
    rw [h.layout e]
    exact e.geometry.motion e.stackAligned bound eng b
  obtain ⟨inc,setup⟩ := bound.move_binding e.geometry b (h.wrapper e)
  rw [← h.layout e eng] at inc setup
  have align : (moveArgs a eng b s).sp.toNat % 16 = 0 := by
    rw [h.layout e]
    have eq := e.geometry.child_align e.stackAligned
    exact eq
  refine ⟨?_,⟨eng.remove,h.services e ins env ci⟩,setup⟩
  have link : s.regs.get? .x1 = some (linkPC (buffers a) (moveSite b)) := h.link
  refine ⟨rfl,h.pc.trans (congrArg some dst.symm),link.trans (congrArg some ret.symm),
    ?_,eng.release b,inc,geom,align,⟨env.bodyAligned b,env.heapAligned⟩,?_,
    h.bodyCode e env,h.heapCode e env,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    change (s.regs.get? j).isSome
    rcases hj with rfl|rfl|rfl
    · rw [show s.regs.get? .x2 = some (Quic.StreamAcked.RISCV64.frame (buffers a)) from h.sp];rfl
    · rw [show s.regs.get? .x10 = some (buffers a).state from h.stateArg];rfl
    · rw [show s.regs.get? .x11 = some ((buffers a).offsetPtr .linuxRV) from h.offsetArg];rfl
  · change Sail.BitVec.access (continuation (d.load (moveSite b))) 0 = 0#1
    rw [ret]
    unfold linkPC
    rw [bound.base]
    exact address_aligned e _ (by cases b <;> decide)
  · intro v hit
    change ((moveArgs a eng b s).code .linuxRV).Contains v ∨
      ((moveArgs a eng b s).callee .linuxRV).Contains v at hit
    rw [h.layout e] at hit
    exact env.protectedText b v (hit.imp id Or.inl)
  · exact fun t f => e.live t (h.frame i f)
  · exact fun t f => e.translation t (h.frame i f)
  · exact fun t f => env.bodyFetch b t (h.frame i f)
  · exact fun t f => env.heapFetch t (h.frame i f)
  · exact fun v q n ok => e.writeInjective v q n (h.writable e i ok)
  · exact fun v n ok => e.writeLinear v n (h.writable e i ok)
  · exact fun v n ok => e.writesApart v n (h.writable e i ok)
  · exact fun t f v n ok => e.loads t (h.frame i f) v n (h.readable e i ok)
  · exact fun t f v n ok => e.stores t (h.frame i f) v n (h.writable e i ok)

end Quic.StreamAcked.RISCV64
