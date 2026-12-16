import Proofs.QuicRefLostLossGeom

namespace Quic.RefLost.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.StreamLost.Linked (entry childPC sites Incoming text)
open Quic.StreamLoss.Registered (Loan calleeSize Holds frameSize stackLimit)

set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {z : LossLink d} {orig m : Bytes} {off : Address} {w : Loan}
variable {q : StreamLost.Request} {a : Input orig p}

theorem Geometry.child_frame (g : Geometry pr p) {v : Address}
    (h : ((streamBuffers z p off).frame pr).Contains v) :
    (p.stackWrite pr).Contains v :=
  g.child_stack (z := z) (off := off)
    ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (Nat.sub_le _ _) _)⟩

theorem Transfer.valid (x : Transfer pr a q m off) (g : Geometry pr p)
    (bound : Bound d p) (code : StreamCode z p w) (align : p.sp.toNat % 16 = pr.stack) :
    StreamLoss.Registered.Valid pr (streamBuffers z p off) (streamSite pr) w := by
  let c := streamBuffers z p off
  have ram {v : Address} (h : c.ram.Contains v) : p.ram.Contains v := x.slot_contains g h
  have input {v : Address} (h : c.input.Contains v) : (p.stackWrite pr).Contains v := g.arg_stack h
  have stack {v : Address} (h : (c.stack pr).Contains v) : (p.stackWrite pr).Contains v :=
    g.child_stack (z := z) (off := off) h
  have st := bound.streamSetup z off
  have cover {r : Region} (hr : r ∈ [c.ram,c.input,c.stack pr]) (v : Address) (hv : r.Contains v) :
      p.ram.Contains v ∨ (p.stackWrite pr).Contains v := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact Or.inl (ram hv)
    · exact Or.inr (input hv)
    · exact Or.inr (stack hv)
  have allowed (r : Region) (hr : r ∈ [streamText d,rangeText z]) :
      r.Valid ∧ c.ram.Disjoint r ∧ c.input.Disjoint r ∧ (c.stack pr).Disjoint r ∧
      ∀ v, r.Contains v → w.executable v := by
    obtain ⟨valid,data,sp,_⟩ := code.code _ hr
    exact ⟨valid,fun v h => data v (ram h),fun v h => sp v (stack_in (input h)),
      fun v h => sp v (stack_in (stack h)),code.exec _ (List.mem_cons_of_mem _ hr)⟩
  refine ⟨g.child_space,⟨?_,g.arg_align align,g.child_align align⟩,
    Nat.le_trans (x.slot_inside g).2 g.stateValid,
    Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 32) _) g.arg_valid,?_,
    ⟨fun v r i => g.stateApart _ (ram r) (stack_in (input i)),
     fun v r t => g.stateApart _ (ram r) (stack_in (stack t)),?_⟩,
    ?_,code.distinct,⟨?_,?_⟩,?_,?_,?_⟩
  · change (p.state+off).toNat % 8 = 0
    rw [x.slot g,Nat.add_mod,g.aligned.1,x.aligned]
  · change ((streamBuffers z p off).stack pr).base.toNat + stackLimit pr ≤ 2^64
    rw [g.child_top]
    exact Nat.le_of_lt (p.frameBase pr).isLt
  · intro v i t
    have lo : (p.arg pr).toNat ≤ v.toNat := i.1
    have hi : v.toNat < ((streamBuffers z p off).stack pr).base.toNat + stackLimit pr := t.2
    rw [g.child_top] at hi
    rw [g.arg_nat] at lo
    omega
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨st.2.1,
        fun v h u => g.codeApart _ (by simp : p.ram ∈ _) v (ram h) (st.2.2 _ u),
        fun v h u => g.codeApart _ (by simp : p.stackRead pr ∈ _) v (stack_in (input h)) (st.2.2 _ u),
        fun v h u => g.codeApart _ (by simp : p.stackRead pr ∈ _) v (stack_in (stack h)) (st.2.2 _ u),
        fun v h => code.exec _ List.mem_cons_self v (st.2.2 _ h)⟩
    · exact allowed r hr
  · exact (code.code (streamText d) (by simp)).2.2.2 _ (bound.within .stream)
  · exact (code.code (rangeText z) (by simp)).2.2.2 _ (bound.within .stream)
  · exact fun _ hr v hv => code.read v (cover hr v hv)
  · intro r hr v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    apply code.write
    rcases hr with rfl|rfl
    · exact Or.inl (ram hv)
    · exact Or.inr (g.child_frame (z := z) (off := off) hv)
  · intro pair hp
    obtain ⟨r,s⟩ := code.apart pair hp
    exact ⟨fun v h y => r v h (ram y),fun v h y => s v h (stack y),fun _ v h y => s v h (input y)⟩

end Quic.RefLost.Registered
