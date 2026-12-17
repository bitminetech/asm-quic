import Proofs.QuicStreamFreeARM64
import Proofs.QuicConnFreeBridge

namespace Quic.StreamFree.ARM64

open Quic.Baseline Quic.StreamFree.Registered
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load)

set_option maxRecDepth 25000
set_option maxHeartbeats 2000000

variable {os : OS} {load : Load os.profile} {a : Invocation os}
  {m out : Bytes} {ops : List Action}

/-- Run a previously established release plan whose arena agrees with
    the loaded memory on the entire supplied extent. No equality of bytes
    outside the arena is needed. -/
theorem execute_view (e : Loaded load a)
    (view : ∀ i < (buffers a).extent, original a i = m i)
    (plan : Plan a.input.layout (buffers a).extent a.input.heap.start .enter m ops .returned out) :
    let log := ops.flatMap (trace (publicKey a.input))
    ∃ t, Runs a log a.initial t ∧ Done a out t ∧
      Scoped os.profile (buffers a) log ∧ log.length ≤ (ops.map charge).sum := by
  cases plan with
  | cons step rest =>
    cases step with
    | enter d =>
      obtain ⟨s, run, c, pc⟩ := enter_loop e
      have ctrl : Control a m s := { c with view := fun i hi => (c.view i hi).trans (view i hi) }
      have part := segment_bounds e.geometry (sizes os (buffers a)) (stackMod e) a.input
        (Segment.enter d)
      have next : atPhase a (.loop false) m s := ⟨ctrl, pc⟩
      obtain ⟨t, tail, done, safe, length⟩ :=
        ((refinement os)).execute (load := load) (a := a) (s := s) e rest next
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      refine ⟨t, run.append tail, done, part.1.append safe, ?_⟩
      rw [List.length_append]
      exact Nat.add_le_add part.2 length

theorem execute_schedule (e : Loaded load a)
    (view : ∀ i < (buffers a).extent, original a i = m i)
    (plan : Plan a.input.layout (buffers a).extent a.input.heap.start .enter m
      (operations (publicKey a.input)) .returned out) :
    let log := (operations (publicKey a.input)).flatMap (trace (publicKey a.input))
    ∃ t, Runs a log a.initial t ∧ Done a out t ∧
      Scoped os.profile (buffers a) log ∧
      log.length ≤ 160 + 40 * a.input.layout.prior.length +
        2424 * (a.input.tx.length + a.input.rx.length) := by
  obtain ⟨t, run, done, scope, length⟩ := execute_view e view plan
  exact ⟨t, run, done, scope, Nat.le_trans length (budget _ _ _ _ _)⟩

end Quic.StreamFree.ARM64
