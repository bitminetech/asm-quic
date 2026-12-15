import Expected.QuicStreamResetLocalSite
import Proofs.QuicStreamResetLocalGeometry

namespace Quic.StreamResetLocal.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)

variable {profile : Profile} {p : Buffers} {l : Load profile} {read now : Address → BitVec 8}

theorem within {r : Region} (valid : r.Valid) {i : Nat} (hi : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at valid
  unfold Region.Contains
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem Geometry.imageSafe (g : Geometry profile p) {r : Region} (mem : r ∈ images profile p)
    (v : Address) (hit : r.Contains v) : ¬ allowed p v := by
  rintro (st|stack)
  · unfold images at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact g.child.stateApart _ (by simp) v st hit
    · exact g.room.child.stateApart _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) v st hit
    · exact g.child.stateApart _ (by simp) v st hit
  · exact g.outerStack r (List.mem_append_right _ mem) v (writable_readable _ stack) hit

theorem Site.transfer (g : Geometry profile p) (site : Site p l read)
    (same : ∀ v, ¬ allowed p v → now v = read v) :
    D.callerBinding l (p.drop profile) now ∧ D.Setup l (p.drop profile) now := by
  obtain ⟨entry,pair,member,call,h⟩ := site
  have keep (op) (hit : op ∈ pair.1 ++ [(pair.2.site,pair.2.call ++ pair.2.next)]) :
      let pc := op.1 + l.slide
      let r : Region := ⟨pc,op.2.length⟩
      r.Valid ∧ p.stateRegion.Disjoint r ∧ ((p.drop profile).stackRead profile).Disjoint r ∧
      ((p.receiver profile).stackRead profile).Disjoint r ∧ readsImage now pc op.2 := by
    obtain ⟨valid,stack,recv,code,loaded⟩ := h op hit
    refine ⟨valid,?_,stack,recv,?_⟩
    · intro v st inR
      let pc := op.1 + l.slide
      let i := v.toNat - pc.toNat
      change pc.toNat ≤ v.toNat ∧ v.toNat < pc.toNat + op.2.length at inR
      have eq : pc + BitVec.ofNat 64 i = v := by
        apply BitVec.eq_of_toNat_eq
        unfold i
        have := v.isLt
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      have inCode := code i (by change i < op.2.length; unfold i; omega)
      rw [show op.1 + l.slide = pc from rfl,eq] at inCode
      exact g.codeSafe v inCode (Or.inl st)
    · exact fun i hi => (same _ (g.codeSafe _ (code i hi))).trans (loaded i hi)
  refine ⟨⟨entry,pair,member,call,?_⟩,pair,member,call,?_⟩
  · obtain ⟨valid,state,stack,_,body⟩ := keep (pair.2.site,pair.2.call ++ pair.2.next) (by simp)
    rw [l.callIdentity,call]
    exact ⟨valid,state,stack,body⟩
  · exact fun op hit => keep op (List.mem_append_left _ hit)

theorem transferDispatch {d : D.Links profile} (g : Geometry profile p)
    (dispatch : D.Dispatch l (p.drop profile) d read)
    (same : ∀ v, ¬ allowed p v → now v = read v) : D.Dispatch l (p.drop profile) d now := by
  obtain ⟨entry,edge,member,call,valid,state,stack,inCode,body⟩ := dispatch.window
  refine ⟨dispatch.resolved,dispatch.room,entry,edge,member,call,valid,state,stack,inCode,?_⟩
  exact fun i hi => (same _ (g.imageSafe (r := (p.drop profile).code profile)
    (by simp [images]) _ (inCode i hi))).trans (body i hi)

end Quic.StreamResetLocal.Registered
