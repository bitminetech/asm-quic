import Proofs.QuicHeapFreeReference
import Proofs.QuicPut24Contract

namespace Quic.HeapFree.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes Heap writes_frame)
open Quic.Put24.Contract (Profile direct_target_after_slide)

theorem output_frame {mem : Bytes} {p : Buffers} {heap : Heap (stateBytes mem p) p.extent}
    {a : Nat} (outside : ¬ changed mem p heap a) :
    outputBytes mem p heap a = mem a := by
  unfold outputBytes
  split
  · rename_i inside
    unfold after
    rw [writes_frame]
    · unfold stateBytes
      rw [Nat.add_sub_of_le inside.1]
    · intro w member
      by_cases low : a - p.state.toNat < w.offset
      · exact Or.inl low
      · apply Or.inr
        show w.offset + w.width ≤ a - p.state.toNat
        by_cases high : w.offset + w.width ≤ a - p.state.toNat
        · exact high
        · exact False.elim (outside ⟨w, member, by omega, by omega⟩)
  · rfl

theorem input_frame {p : Buffers} {text stackBytes : Nat} (lease : Leases p text stackBytes)
    {mem : Bytes} {heap : Heap (stateBytes mem p) p.extent} {j : Nat} (small : j < 8) :
    outputBytes mem p heap (p.offset.toNat + j) = mem (p.offset.toNat + j) := by
  have pos : p.offset.toNat + j < 2^64 := by
    have v : p.offsetRegion.Valid := lease.valid _ (by simp)
    change p.offset.toNat + 8 ≤ 2^64 at v
    omega
  let addr := BitVec.ofNat 64 (p.offset.toNat + j)
  have exactAddr : addr.toNat = p.offset.toNat + j := Nat.mod_eq_of_lt pos
  have offset : p.offsetRegion.Contains addr := by
    unfold Region.Contains Buffers.offsetRegion
    rw [exactAddr]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left small _⟩
  unfold outputBytes
  apply if_neg
  intro alias
  have state : p.stateRegion.Contains addr := by
    unfold Region.Contains Buffers.stateRegion
    rwa [exactAddr]
  exact lease.stateApart _ (by simp) addr state offset

theorem output_zero {mem : Bytes} {p : Buffers} {heap : Heap (stateBytes mem p) p.extent}
    (zero : offsetWord mem p = 0) :
    outputBytes mem p heap = mem := by
  funext a
  unfold outputBytes
  rw [zero, zero_after]
  split
  · rename_i inside
    exact congrArg mem (Nat.add_sub_of_le inside.1)
  · rfl

structure Implements {profile : Profile} (m : Model profile) : Prop where
  status : Executions m (fun _ _ _ t => m.statusWord t = 0)
  byteResult : ByteResult m
  leases : ∀ l s, m.entry l s → Leases (m.buffers l s) m.image.length m.stackBytes
  access : Executions m (fun l s es _ =>
    ∀ e ∈ es, permitted (m.buffers l s) m.image.length m.stackBytes e)
  abi : Executions m (fun l s _ t => m.returned l s t)
  total : ∀ l s, m.entry l s → ∃ es t, m.run l s es t
  bound : Executions m (fun _ _ es _ => es.length ≤ 2400)
  publicTrace : Trace m
  effects : Executions m (fun l _ es _ => m.externalActions l es = [])

theorem baseline {profile : Profile} {m : Model profile} (h : Implements m) :
    Equal (requirements m) := by
  have fits : Executions m (fun l s _ _ =>
      ∀ w ∈ writes (m.heap l s) (offsetWord (m.before s) (m.buffers l s)),
        w.offset + w.width ≤ (m.buffers l s).extent) := by
    intro l s _ _ _ _ w mem
    exact writes_fit (m.heap l s) w mem
  have input : Executions m (fun l s _ t =>
      let a := (m.buffers l s).offset.toNat
      ∀ j < 8, m.after t (a + j) = m.before s (a + j)) := by
    intro l s es t allowed run
    dsimp only
    intro j hj
    rw [h.byteResult l s es t allowed run]
    exact input_frame (h.leases l s allowed) hj
  have noOp : NoOp m := by
    intro l s es t allowed run zero
    rw [h.byteResult l s es t allowed run]
    exact output_zero zero
  have rollback : Rollback m := by
    intro l s es t allowed run failure
    exact False.elim (failure (h.status l s es t allowed run))
  have frame : Frame m := by
    intro l s es t allowed run address away
    rw [h.byteResult l s es t allowed run]
    exact output_frame away
  have timing : ∀ (cost : Event → Nat) (retire : Nat),
      Observation m (fun es => es.length * retire + (es.map cost).sum) := by
    intro cost retire l l' s s' es es' t t' allowed allowed' run run' publicEq
    have eq := h.publicTrace l l' s s' es es' t t' allowed allowed' run run' publicEq
    change es = es' at eq
    rw [eq]
  exact ⟨h.status, fits, h.byteResult, input, rollback, ⟨noOp, h.byteResult⟩, ⟨frame, h.access⟩,
    ⟨⟨frame, h.access⟩, h.effects⟩, ⟨⟨h.total, h.bound⟩, h.effects⟩,
    h.effects, h.effects, h.effects, h.effects, h.effects,
    ⟨direct_target_after_slide _, h.abi⟩, ⟨⟨frame, h.access⟩, h.effects⟩, h.effects,
    ⟨h.total, h.bound⟩, ⟨⟨h.total, h.bound⟩, h.effects⟩, ⟨h.byteResult, frame⟩,
    h.publicTrace, h.publicTrace, timing, ⟨h.byteResult, frame⟩, timing, h.effects,
    ⟨rollback, h.effects⟩, h.effects, h.effects⟩

end Quic.HeapFree.Registered
