import Proofs.QuicFrameStreamArguments
import Proofs.QuicFrameStreamBinding

namespace Quic.FrameStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {p : Profile} {b : Buffers} {d : Nat} {l : Load p} {c : Calls p}


theorem childRoom (g : Geometry p b) :
    OnStreamFrame.Registered.writable p ≤ b.inner.sp.toNat := by
  have := g.below
  rw [g.receiverStack,g.child_nat,g.fp_nat]
  unfold writable at *
  omega

theorem innerBelow (g : Geometry p b) :
    (b.inner.stack p).base.toNat + (b.inner.stack p).size ≤ (b.fp p).toNat := by
  have h := g.below
  rw [OnStreamFrame.Registered.Buffers.stack]
  dsimp only
  rw [g.stackEq,g.stack_nat,g.fp_nat]
  unfold writable at *
  omega


variable {m : Bytes} {r : Resources b m} {h : Header}

theorem inInput (g : Geometry p b) : inside (b.stack p) b.inner.request 48 := by
  rw [g.receiverArgs]
  exact Geometry.inStack (g.frameWord (by cases p <;> decide) (by decide))

theorem inputAbove (g : Geometry p b) :
    (b.fp p).toNat ≤ b.inner.request.toNat := by
  rw [g.receiverArgs,g.args_absolute]
  omega

theorem receiverLive {u} (a : u ∈ b.inner.images p) : u ∈ b.images p :=
  List.mem_cons_of_mem _ a

theorem dataInside (g : Geometry p b) (ok : decoded r = some h)
    (pos : 0 < h.skip+h.count) :
    inside b.source (b.receiver h).data (h.skip+h.count) := by
  have size := (headerBounds g ok).2.2.2.2.2.2
  exact inside_offset g.source (d := h.base) (Nat.le_trans size r.extent) pos

theorem dataMem (g : Geometry p b) (ok : decoded r = some h) {v}
    (hit : (b.receiver h).source.Contains v) : b.source.Contains v := by
  have pos : 0 < h.skip+h.count := by
    change (b.receiver h).data.toNat ≤ v.toNat ∧ v.toNat < (b.receiver h).data.toNat + (h.skip+h.count) at hit
    omega
  exact submem (dataInside g ok pos) hit

theorem dataLayout (g : Geometry p b) (ok : decoded r = some h) :
    (b.receiver h).data.toNat % 8 = 0 ∧ (b.receiver h).source.Valid := by
  obtain ⟨_,_,_,align,_,_,size⟩ := headerBounds g ok
  constructor
  · change (b.packet + BitVec.ofNat 64 h.base).toNat % 8 = 0
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    have := g.dataAlign
    omega
  · by_cases pos : 0 < h.skip+h.count
    · exact subvalid g.source (dataInside g ok pos)
    change (b.receiver h).data.toNat + (h.skip+h.count) ≤ 2^64
    omega

theorem receiverGeometry (g : Geometry p b) (ok : decoded r = some h) :
    OnStreamFrame.Registered.Geometry p (b.receiver h) := by
  have ret : (b.code p).Contains b.inner.ret := g.receiverReturn.symm ▸ receiverInside g
  have code : b.code p ∈ b.images p := List.mem_cons_self
  have other := List.pairwise_cons.mp g.images_apart
  have put : ∀ u ∈ (b.receiver h).images p, u ∈ b.images p := fun _ z => receiverLive z
  have sub := other.2
  have stk := g.innerStack
  have inp := inInput g
  have alg : b.inner.request.toNat % 8 = 0 := by
    rw [g.receiverArgs,g.args_absolute]
    have := g.fp_aligned
    have : argOffset p % 8 = 0 := by cases p <;> decide
    omega
  obtain ⟨aligned,valid⟩ := dataLayout g ok
  refine ⟨aligned,valid,?_,?_,alg,g.outputAlign,g.stateAlign,
    show b.inner.sp.toNat % 16 = p.stack by rw [g.receiverStack,g.child_aligned],
    childRoom g,g.peerStack,?_,?_,?_⟩
  · intro u hu x hx hy
    have hsrc := dataMem g ok hx
    simp only [List.mem_cons] at hu
    rcases hu with rfl|rfl|rfl|z
    · exact g.separated b.arena (by simp) x hsrc hy
    · exact g.separated b.answer (by simp) x hsrc hy
    · exact g.separated (b.stack p) (by simp) x hsrc (submem stk hy)
    · exact g.separated u (by simp [put u z]) x hsrc hy
  · exact fun z => g.separated _ (by simp [code] : b.code p ∈ _) _ (dataMem g ok z) ret
  · intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl|rfl|rfl|rfl|h
    · exact subvalid g.stack inp
    · exact g.state
    · exact g.answer
    · exact subvalid g.stack stk
    · exact g.executable (put _ h)
  · simp only [List.pairwise_cons]
    refine ⟨?_,?_,?_,?_,sub⟩
    · intro r hr x hx hy
      have live : (b.stack p).Contains x := submem inp hx
      simp only [List.mem_cons] at hr
      rcases hr with rfl|rfl|rfl|h
      · exact g.stateApart (by simp) x hy live
      · exact g.answerApart (by simp) x hy live
      · have above := inputAbove g
        have below := innerBelow g
        change b.inner.request.toNat ≤ x.toNat ∧ _ at hx
        change _ ∧ x.toNat < (b.inner.stack p).base.toNat + (b.inner.stack p).size at hy
        omega
      · exact g.stackApart (put r h) x live hy
    · intro r hr x hx hy
      simp only [List.mem_cons] at hr
      rcases hr with rfl|rfl|h
      · exact g.stateApart (by simp) x hx (show b.answer.Contains x from hy)
      · exact g.stateApart (by simp) x hx (submem stk hy)
      · exact g.stateApart (by simp [put r h]) x hx hy
    · intro r hr x hx hy
      rcases List.mem_cons.mp hr with rfl|h
      · exact g.answerApart (by simp) x hx (submem stk hy)
      · exact g.answerApart (by simp [put r h]) x hx hy
    · exact fun r h x hx hy => g.stackApart (put r h) x (submem stk hx) hy
  · intro r hr h
    simp only [List.mem_cons] at hr
    rcases hr with rfl|rfl|rfl|rfl|live
    · exact g.stackApart code _ (submem inp h) ret
    · exact g.stateApart (by simp [code]) _ h ret
    · exact g.answerApart (by simp [code]) _ h ret
    · exact g.stackApart code _ (submem stk h) ret
    · exact other.1 r live _ ret h

end Quic.FrameStream.Registered
