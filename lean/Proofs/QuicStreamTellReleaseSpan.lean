import Proofs.QuicStreamTellReleaseGeometry

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem subvalid subinside stackWritable)

variable {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p} {deps : Dependencies p}

theorem ReleaseSpan.geometry (z : ReleaseSpan p b calls deps) (g : Geometry p b)
    (entry : l.linkedEntry = (linkMap p).entry) (placed : Located l calls b)
    (links : Resolved l calls) :
    StreamFree.Registered.Geometry p (releaseArgs p b calls deps) := by
  have stack := releaseStack p b calls deps
  have low := g.releaseLow calls deps
  have ret := releaseResume g entry placed links
  have state : ∀ v, b.state.Contains v → ¬ (b.scratch p).Contains v :=
    fun v h t => (List.pairwise_cons.mp g.apart).1 _ (by simp) v h (submem (Geometry.scratchStack p b) t)
  refine ⟨⟨g.aligned _ (by simp [releaseArgs]),g.cellAligned (sharedFits p) (by cases p <;> decide)⟩,
    ?_,g.state,subvalid g.scratch g.offsetCell,subvalid g.scratch stack,z.valid,
    fun v h t => state v h (submem g.offsetCell t),?_,?_,?_,z.separate,?_⟩
  · change stackWritable p ≤ (b.fp p - BitVec.ofNat 64 p.stack).toNat
    rw [g.nested_sp]
    have := g.fp_nat
    have := g.below
    unfold writable depth at *
    omega
  · intro r hr v h hit
    rcases List.mem_cons.mp hr with rfl | hr
    · exact state v h (submem stack hit)
    · exact (z.protectedData _ hr _ hit).1 h
  · intro r hr v h hit
    rcases List.mem_cons.mp hr with rfl | hr
    · change (cell p b (sharedOffset p)).toNat ≤ v.toNat ∧ _ at h
      have le := h.1
      rw [g.cellNat (sharedFits p)] at le
      have lt : v.toNat < ((releaseArgs p b calls deps).stackBase p).toNat + (stackWritable p+p.stack) := hit.2
      omega
    · exact (z.protectedData _ hr _ hit).2.2.2 (submem g.offsetCell h)
  · exact fun r hr v h hit => (z.protectedData _ hr _ hit).2.2.2 (submem stack h)
  · intro r hr hit
    rcases List.mem_cons.mp hr with rfl|hr
    · exact (g.codeProtected ret).1 hit
    rcases List.mem_cons.mp hr with rfl|hr
    · exact (g.codeProtected ret).2.2.2 (submem stack hit)
    · exact z.apart r hr _ ret hit

end Quic.StreamTell.Registered
