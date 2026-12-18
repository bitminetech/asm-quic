import Proofs.QuicRecordSentCopyGeometry
import Proofs.QuicRecordSentSite

namespace Quic.RecordSent.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Copy.Registered (Model Access)
open Quic.StreamFree.Registered (submem)

variable {p : Profile} {b : Buffers} {x : Input}

theorem copy_facts {m : Model p} (eq : Equal (Copy.Registered.requirements m))
    {l : Load p} {s : m.Initial} (h : m.entry l s) :
    let k := m.key l s
    ∃ t, m.run l s (m.trace k) t ∧
      Copy.Copied (m.before s) (m.after t) k.dst k.src k.count ∧
      m.abi l s t ∧ m.frame l s t ∧
      (m.trace k).length ≤ m.bound k.count ∧
      ∀ e ∈ m.trace k, (Region.mk k.entry (Copy.Registered.imageSize p)).Contains e.pc := by
  have runs : Copy.Registered.Bounded m := eq.terminationAndBounds
  have out : Copy.Registered.CopyResult m := eq.referenceOutput
  have abi : Copy.Registered.Returned m := eq.callingConvention.2
  have footprint : Copy.Registered.TraceFootprint m := eq.memoryBounds
  obtain ⟨t,run⟩ := runs.1 l s h
  exact ⟨t,run,out l s t h run,(abi l s t h run).1,(abi l s t h run).2,
    runs.2 l s h,fun e he => (footprint l s h e he).1⟩

set_option maxRecDepth 30000 in
theorem Geometry.copy_away (g : Geometry p b) (x : Input) :
    ¬ (Region.mk (b.copyBuffers p x).entry (Copy.Registered.imageSize p)).Contains
      (b.copyBuffers p x).returnPC := by
  have member : b.copyCode p ∈ (b.images p).tail := by simp [Buffers.images]
  have distinct : (b.code p).Disjoint (b.copyCode p) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp g.apart).2).2).2).1 _ member
  have ret : (b.code p).Contains (b.copyBuffers p x).returnPC := by
    cases p <;> first
      | exact g.site (d := 148) (by change 148 < 256; decide)
      | exact g.site (d := 152) (by change 152 < 268; decide)
      | exact g.site (d := 159) (by change 159 < 276; decide)
  exact fun hit => distinct _ ret ⟨hit.1,Nat.lt_of_lt_of_le hit.2
    (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

theorem copy_early {α : Type} (events : List α) (f : α → Access)
    (g : Geometry p b)
    (trace : ∀ e ∈ events.map f, (Region.mk b.copy (Copy.Registered.imageSize p)).Contains e.pc)
    (target : Address) (ret : (b.copyBuffers p x).returnPC = target) :
    ∀ e ∈ events, (f e).pc ≠ target := by
  intro e he bad
  have hit := trace _ (List.mem_map_of_mem he)
  rw [bad,← ret] at hit
  exact g.copy_away x hit

end Quic.RecordSent.Registered
