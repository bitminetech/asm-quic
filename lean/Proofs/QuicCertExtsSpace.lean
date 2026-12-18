import Expected.QuicCertExtsLayout

namespace Quic.CertExts.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

theorem Geometry.codeProtected {p : Profile} {b : Buffers} (g : Geometry p b)
    {v : Address} (exec : Executable p b v) : untouched p b v := by
  obtain ⟨r,member,contains⟩ := exec
  have answer := (List.pairwise_cons.mp g.apart).1
  have stack := (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1
  refine ⟨fun h => answer r (List.mem_cons_of_mem _ member) _ h contains, ?_⟩
  intro h
  apply stack r member _ _ contains
  simp only [Buffers.scratch,Buffers.stack,Region.Contains,stackBudget] at h ⊢
  omega

end Quic.CertExts.Registered
