import Expected.QuicStreamOutIndexCall
import Proofs.QuicStreamOutIndex
import Proofs.QuicStreamOutReadWord

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt subvalid)

variable {p : Profile} {b : Buffers}

theorem indexReplay (m : StreamIndex.Registered.Machine p)
    (cert : Equal m.Requirements) (l : Load p) (s : m.State) (entry : m.admitted l s) :
    ∃ t, m.fetched l s (StreamIndex.Registered.trace p (m.publicKey l s)) t ∧
      m.status t = some 0 ∧ m.returned l s t ∧ m.Output s t ∧
      StreamIndex.Registered.Footprint p (m.publicKey l s) := by
  obtain ⟨t,run⟩ := cert.terminationAndBounds.1 l s entry
  exact ⟨t,run,cert.referenceStatus l _ _ _ entry run,
    cert.callingConvention.2 l _ _ _ entry run,cert.referenceOutput l _ _ _ entry run,
    cert.memoryBounds l _ _ _ entry run⟩

theorem Geometry.indexLayout (g : Geometry p b) {table offset : Address}
    (tab : table = BitVec.ofNat 64 b.table) (idx : offset = BitVec.ofNat 64 b.streamOffset) :
    ∃ layout : StreamIndex.Layout table offset,
      layout.stream.stateBase = b.arena ∧
      tablePtr b = layout.stream.stateBase + BitVec.ofNat 64 Quic.StreamAt.metadataOffset ∧
      (Region.mk (indexOutput p b) 8).Disjoint ⟨layout.stream.stateBase, layout.stream.stateSize⟩ := by
  subst table offset
  obtain ⟨layout,base,size,_⟩ := g.layout
  refine ⟨layout,base,?_,?_⟩
  · rw [base];rfl
  · rw [base,size]; exact g.indexApart.1

theorem Geometry.indexCode (g : Geometry p b) (text : IndexRegion p b) :
    (Region.mk (indexOutput p b) 8).Disjoint (indexText p b) := by
  intro v hit
  exact text.stack v (Quic.StreamFree.Registered.submem (Geometry.scratchStack p b)
    (Quic.StreamFree.Registered.submem g.indexCells.2.1 hit))

theorem Geometry.indexTable (g : Geometry p b) :
    (Region.mk (indexOutput p b) 8).Disjoint ⟨tablePtr b,8⟩ := by
  intro v hit tab
  exact g.indexApart.1 v hit (Quic.StreamFree.Registered.submem g.tableCell.1 tab)

theorem Installed.table {m t : Bytes} {slots : List (Nat × Address)}
    (bank : Installed p b m t slots) (g : Geometry p b)
    {word : Word} (fields : Inputs b word)
    (initial : word (tablePtr b) = wordAt m (tablePtr b)) :
    wordAt t (tablePtr b) = BitVec.ofNat 64 b.table := by
  have same : wordAt t (tablePtr b) = wordAt m (tablePtr b) := by
    apply sameWord g.state g.tableCell.1
    intro v hit
    exact bank.outside v (fun w => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) v hit
      (Quic.StreamFree.Registered.submem (Geometry.scratchStack p b) w))
  rw [same,← initial,tablePtr,← fields.table,BitVec.ofNat_toNat,BitVec.setWidth_eq]

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (wordAt written subvalid subinside wordPreserved)

variable {m t u : Bytes} {slots : List (Nat × Address)}
    {v w : Address}

/-- Child stores below the caller's frame preserve every saved word,
    including local inputs that remain live across the call. -/
theorem Installed.below (bank : Installed p b m t slots)
    (hit : inside (b.scratch p) v 8) (low : v.toNat + 8 ≤ (b.fp p).toNat)
    (eq : u = written t v w) : Installed p b m u slots := by
  subst u
  refine ⟨?_,?_,bank.aligned⟩
  · intro x outside
    have no : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8) := by
      intro h
      apply outside
      unfold Region.Contains
      unfold inside at hit
      omega
    simp only [written,Quic.HeapAlloc.Write.apply,no,if_false,bank.outside x outside]
  · intro d value mem
    have := (bank.aligned d value mem).2.1
    rw [wordPreserved _ _ _ _ (by omega),bank.value _ _ mem]

end Quic.StreamOut.Registered
