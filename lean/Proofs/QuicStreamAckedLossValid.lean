import Proofs.QuicStreamAckedLossSpace
import Proofs.QuicStreamAckedLossEdge
import Proofs.QuicStreamAckedMoveImages

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamLost.Linked (sites childPC text entry)
open Quic.StreamLoss.Registered (frameSize stackLimit Holds)
open Quic.RangesAdd (Interval)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {v : Address} {s : Nat} {m orig : Bytes} {r : Interval}

set_option maxHeartbeats 1200000

theorem Recovery.admit (recov : Recovery d p s) (g : Geometry pr p)
    (align : p.sp.toNat % 16 = pr.stack) (fit : s+352 ≤ p.extent) (slot : s % 8 = 0)
    (bound : Bound d p)
    (im : ∀ i (hi : i < (image pr).length), m (p.entry.toNat+i) = (image pr)[i]) :
    StreamLoss.Registered.Valid pr (lossLayout p pr s) (lossSite pr) (lossLoan p pr s) := by
  let c := lossLayout p pr s
  obtain ⟨body,child,dist⟩ := recov.images
  obtain ⟨valid,window,_⟩ := bound.loss_window s im
  have ret := bound.within .retry
  rw [bound.ret] at ret
  have ram : ∀ v, c.ram.Contains v → p.ram.Contains v := fun _ h => g.loss_ram fit h
  have loc : ∀ v, c.input.Contains v → (p.stackWrite pr).Contains v := fun _ h => g.loss_local h
  have stk : ∀ v, (c.stack pr).Contains v → (p.stackWrite pr).Contains v := fun _ h => g.loss_stack_in h
  have lo : inside (p.stackWrite pr) c.input.base c.input.size :=
    ⟨g.arg_area.1,Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 32) _) g.arg_area.2⟩
  refine ⟨g.loss_space s,⟨?_,g.arg_align align,g.child_align align⟩,g.loss_valid fit,
    g.grant_valid lo,g.grant_valid (g.loss_stack s),
    ⟨fun v a b => g.stateApart v (ram v a) (stack_in (loc v b)),
      fun v a b => g.stateApart v (ram v a) (stack_in (stk v b)),g.loss_separate s⟩,?_,dist,
    ⟨body.2.2.2 _ ret,child.2.2.2 _ ret⟩,?_,?_,by simp [lossLoan]⟩
  · rw [g.loss_state fit]
    have := g.aligned.1
    omega
  · intro z hz
    have sub : z.Valid ∧ (∀ v, z.Contains v → ¬ mutable pr p v) ∧
        (∀ v, z.Contains v → (lossLoan p pr s).executable v) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl
      · exact ⟨valid,fun v h => g.protect_code (window v h),fun v h => .inl (window v h)⟩
      · exact ⟨body.1,fun _ h => text_protected body h,fun _ h => .inr (.inl h)⟩
      · exact ⟨child.1,fun _ h => text_protected child h,fun _ h => .inr (.inr h)⟩
    exact ⟨sub.1,fun v h z => sub.2.1 v z (.inl (ram v h)),
      fun v h z => sub.2.1 v z (.inr (loc v h)),fun v h z => sub.2.1 v z (.inr (stk v h)),sub.2.2⟩
  · intro z hz v h
    have read : p.ram.Contains v ∨ (p.stackRead pr).Contains v := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl
      · exact .inl (ram v h)
      · exact .inr (stack_in (loc v h))
      · exact .inr (stack_in (stk v h))
    exact ⟨read,read⟩
  · intro z hz v h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact .inl (ram v h)
    · exact .inr (g.loss_frame_in h)

end Quic.StreamAcked.Registered
