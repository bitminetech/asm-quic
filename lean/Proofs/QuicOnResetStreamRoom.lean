import Proofs.QuicOnResetStreamBinding
import Proofs.QuicOnResetStreamBridge

namespace Quic.OnResetStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapFree.Registered (inside)

variable {p : Profile} {b : Buffers} {v : Address} {n : Nat}

def depth (p : Profile) := StreamDropRx.Registered.stackWritable p

theorem depthRoom (p : Profile) : 2 * depth p ≤ PeerStream.Registered.writable p ∧
    depth p < 2^64 ∧ p.stack ≤ depth p := by
  cases p <;> decide +kernel

theorem Geometry.childBelow (g : Geometry p b) : 2 * depth p ≤ (b.childSP p).toNat := by
  rw [← g.peerStack]
  exact Nat.le_trans (depthRoom p).1 (childRoom g)

theorem Geometry.dropNat (g : Geometry p b) :
    ((b.drop p).stackBase p).toNat = (b.childSP p).toNat - depth p := by
  have := (depthRoom p).2.1
  have := g.childBelow
  change (b.childSP p - BitVec.ofNat 64 (depth p)).toNat = _
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,BitVec.toNat_ofNat]; omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (depthRoom p).2.1]

theorem Geometry.dropRead (g : Geometry p b) :
    inside (b.stack p) ((b.drop p).stackBase p) (depth p + p.stack) := by
  have := (depthRoom p).1
  have := g.below
  simp only [inside,Buffers.stack,g.stack_nat,g.dropNat,g.child_nat,g.fp_nat]
  unfold writable at *
  omega

theorem Geometry.dropWrite (g : Geometry p b) :
    inside (b.peer.scratch p) ((b.drop p).stackBase p) (depth p) := by
  have := (depthRoom p).1
  have := g.below
  simp only [inside,PeerStream.Registered.Buffers.scratch,g.stackEq,g.stack_nat,
    g.dropNat,g.child_nat,g.fp_nat]
  unfold writable at *
  omega


theorem dropInside (g : Geometry p b) : (b.code p).Contains (b.dropResume p) := by
  unfold Buffers.dropResume
  apply g.site
  change _ < (fetchImage p).length
  cases p <;> decide +kernel

theorem dropGeometry (g : Geometry p b) :
    StreamDropRx.Registered.Geometry p (b.drop p) := by
  have stk := g.dropRead
  have out := g.answerWords.2.1
  have code : (b.drop p).code p ∈ b.images p := by simp [Buffers.images]
  have heap : (b.drop p).callee p ∈ b.images p := by simp [Buffers.images]
  have body : b.code p ∈ b.images p := List.mem_cons_self
  have separate := (List.pairwise_cons.mp g.images_apart).1
  have returnPC := dropInside g
  have depthFit : depth p ≤ (b.childSP p).toNat := by have := g.childBelow; omega
  refine ⟨⟨g.stateAlign,g.answerWords.2.2.2⟩,depthFit,g.state,subvalid g.answer out,
    subvalid g.stack stk,g.executable code,g.executable heap,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx hy => g.stateApart (by simp) x hx (submem out hy)
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact fun x hx hy => g.stateApart (by simp) x hx (submem stk hy)
    · exact g.stateApart (by simp [code])
    · exact g.stateApart (by simp [heap])
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact fun x hx hy => g.answerApart (by simp) x (submem out hx) (submem stk hy)
    · exact fun x hx hy => g.answerApart (by simp [code]) x (submem out hx) hy
    · exact fun x hx hy => g.answerApart (by simp [heap]) x (submem out hx) hy
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact fun x hx hy => g.stackApart code x (submem stk hx) hy
    · exact fun x hx hy => g.stackApart heap x (submem stk hx) hy
  · exact (List.pairwise_cons.mp (List.pairwise_cons.mp g.images_apart).2).1 _ (by simp)
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact fun hit => g.stateApart (by simp [body]) _ hit returnPC
    · exact fun hit => g.stackApart body _ (submem stk hit) returnPC
    · exact separate _ (by simp) _ returnPC
    · exact separate _ (by simp) _ returnPC

end Quic.OnResetStream.Registered
