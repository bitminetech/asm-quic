import Proofs.QuicOnOpenStreamCommitGeometry
import Proofs.QuicOnOpenStreamBaseline

namespace Quic.OnOpenStream.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {x y : Input}

theorem Public.choice (h : Public x y) : x.opened = y.opened := by
  unfold Input.opened
  by_cases active : x.Active
  · rw [if_pos active,if_pos (h.active.mp active),h.selected active]
  · rw [if_neg active,if_neg (mt h.active.mpr active)]

set_option maxHeartbeats 1500000

theorem Public.key (h : Public x y) (ext : x.extent = y.extent) (yes : x.opened.isSome)
    (i : Nat) : assignKey p b x i = assignKey p b y i := by
  have lay := h.layout
  simp only [Input.layout,StreamNew.Layout.mk.injEq] at lay
  obtain ⟨con,cnt,ix⟩ := lay
  have loc : locator x b.state (b.locator p) = locator y b.state (b.locator p) := by
    unfold locator
    rw [con,cnt,ix,ext,h.heap]
  unfold assignKey
  rw [loc,h.server yes,h.opened yes,h.limit yes,h.order yes]

theorem cost_append (es fs : List Observation) : cost (es ++ fs) = cost es + cost fs := by
  simp [cost]

theorem cost_one (e : Observation) : cost [e] = e.cost := by simp [cost]

theorem cost_nil : cost [] = 0 := rfl

theorem cost_steps (es : List Event) : cost (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,← List.singleton_append,cost_append,cost_one,ih,List.length_cons]
    exact Nat.add_comm _ _

end Quic.OnOpenStream.Registered
