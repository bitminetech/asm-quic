import Proofs.QuicConnFindODCIDReference

namespace Quic.ConnFindODCID.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Event Fits LoadPreserved)

set_option maxHeartbeats 3000000

theorem offsetFits (region : Region) (valid : region.Valid) (off width : Nat)
    (positive : 0 < width) (within : off + width ≤ region.size) (kind : Quic.Put24.Contract.Access) :
    Fits region ⟨kind,region.base + BitVec.ofNat 64 off,width⟩ := by
  have size := region.base.isLt
  have nowrap : region.base.toNat + off < 2^64 := by
    unfold Region.Valid at valid
    omega
  have small : off < 2^64 := by omega
  change region.base.toNat ≤ (region.base + BitVec.ofNat 64 off).toNat ∧
    (region.base + BitVec.ofNat 64 off).toNat + width ≤ region.base.toNat + region.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt nowrap]
  omega

theorem addressApart (a b : Region) (aValid : a.Valid) (bValid : b.Valid)
    (disjoint : a.Disjoint b) (i j : Nat) (hi : i < a.size) (hj : j < b.size) :
    a.base + BitVec.ofNat 64 i ≠ b.base + BitVec.ofNat 64 j := by
  have inA := offsetFits a aValid i 1 (by decide) (by omega) .read
  have inB := offsetFits b bValid j 1 (by decide) (by omega) .read
  have accA : a.Contains (a.base + BitVec.ofNat 64 i) := by
    unfold Fits at inA
    exact ⟨inA.1,by have := inA.2; dsimp at *; omega⟩
  have accB : b.Contains (b.base + BitVec.ofNat 64 j) := by
    unfold Fits at inB
    exact ⟨inB.1,by have := inB.2; dsimp at *; omega⟩
  intro eq
  rw [← eq] at accB
  exact disjoint _ accA accB

theorem slotFits (r : Read memory) (m : memory) (b : Buffers) (extent : Extents)
    {code stack : Region} (l : Layout r m b extent code stack) (i off width : Nat)
    (index : i < r.count m b) (within : off + width ≤ ConnAt.stride) :
    ConnAt.slotOffset ConnAt.tableOffset i + off + width ≤ extent.node := by
  have fitted := l.tableFits
  rw [l.table] at fitted
  unfold ConnAt.slotOffset ConnAt.stride at *
  omega

theorem slotAdd (b : Buffers) (i off : Nat) :
    slotAddress b ConnAt.tableOffset i + BitVec.ofNat 64 off =
      b.node + BitVec.ofNat 64 (ConnAt.slotOffset ConnAt.tableOffset i + off) := by
  simp [slotAddress,BitVec.ofNat_add,BitVec.add_assoc]

private theorem spanSubset (p : Profile) (a b : Nat) :
    ∀ st ∈ span p a b, st ∈ instructionWidths p := by
  intro st h
  exact (List.mem_filter.mp h).1

private theorem advanceSubset (p : Profile) :
    ∀ st ∈ advance p, st ∈ instructionWidths p := spanSubset _ _ _

private theorem scannedSubset (p : Profile) (cs : List Check) :
    ∀ st ∈ scanned p cs, st ∈ instructionWidths p := by
  induction cs with
  | nil => exact spanSubset _ _ _
  | cons c cs ih =>
    intro st reached
    rw [scanned, List.mem_append] at reached
    rcases reached with reached | reached
    · exact spanSubset _ _ _ st reached
    · by_cases hit : c = .hit
      · simp [hit] at reached
      · simp only [hit, if_false, List.mem_append] at reached
        exact reached.elim (advanceSubset p st) (ih st)

theorem pathSubset (p : Profile) (path : Path) :
    ∀ st ∈ pathInstructions p path, st ∈ instructionWidths p := by
  cases path with
  | tooSmall =>
    intro st h
    rcases List.mem_append.mp h with h | h <;> exact spanSubset _ _ _ _ h
  | malformed =>
    intro st h
    rcases List.mem_append.mp h with h | h <;> exact spanSubset _ _ _ _ h
  | lookup checks =>
    intro st h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact spanSubset _ _ _ _ h
      · exact scannedSubset _ _ _ h
    · exact spanSubset _ _ _ _ h

theorem instructionsFit (p : Profile) :
    (instructionWidths p).all (fun st => decide (st.1 + st.2 ≤ (image p).length ∧ 0 < st.2)) = true := by
  cases p <;> decide +kernel

theorem fetchFootprint (p : Profile) (k : Public)
    (valid : (Region.mk k.entry (image p).length).Valid) :
    ∀ e ∈ (trace p k).fetches, e.kind = .fetch ∧ Fits ⟨k.entry,(image p).length⟩ e := by
  intro e reached
  obtain ⟨⟨off,width⟩,h,rfl⟩ := List.mem_map.mp reached
  have bounded := List.all_eq_true.mp (instructionsFit p) (off,width) (pathSubset p k.path _ h)
  have ⟨fit, positive⟩ := of_decide_eq_true bounded
  exact ⟨rfl,offsetFits _ valid off width positive fit .fetch⟩

theorem spanLength (p : Profile) (a b : Nat) :
    (span p a b).length ≤ (offsets p).length := by
  exact Nat.le_trans (List.length_filter_le ..) (by simp [instructionWidths]; omega)

theorem scanLength (p : Profile) (cs : List Check) :
    (scanned p cs).length ≤ 46 * cs.length + 2 := by
  induction cs with
  | nil =>
    cases p <;> decide +kernel
  | cons c tail ih =>
    rw [scanned]
    by_cases matched : c = .hit
    · subst c
      simp only [ite_true,List.append_nil,List.length_cons]
      have h : (span p (sites p).start ((sites p).checked[Check.hit.ordinal]?.getD
          (sites p).start)).length ≤ 44 := by
        cases p <;> decide +kernel
      omega
    · simp only [matched, if_false,List.length_append,List.length_cons]
      have h : (span p (sites p).start ((sites p).checked[c.ordinal]?.getD
          (sites p).start)).length ≤ 43 := by
        cases c <;> first | contradiction | cases p <;> decide +kernel
      have a : (advance p).length = 3 := by cases p <;> decide +kernel
      omega

theorem pathLength (p : Profile) (path : Path) (bounded : ∀ l, path = .lookup l → l.length < 65536) :
    (pathInstructions p path).length ≤ 46 * 65535 + 20 := by
  cases path with
  | tooSmall =>
    have h : (pathInstructions p .tooSmall).length ≤ 10 := by cases p <;> decide +kernel
    omega
  | malformed =>
    have h : (pathInstructions p .malformed).length ≤ 10 := by cases p <;> decide +kernel
    omega
  | lookup cs =>
    have bound := bounded cs rfl
    have scan := scanLength p cs
    have pref : (span p 0 ((sites p).start - 1)).length ≤ 12 := by
      cases p <;> decide +kernel
    have fin : (span p (if cs.getLast? = some .hit then (sites p).store else (sites p).miss)
        (image p).length).length ≤ 4 := by
      split <;> cases p <;> decide +kernel
    simp only [pathInstructions, List.length_append]
    omega

theorem actualPathLength (p : Profile) (r : Read memory) (m : memory) (b : Buffers)
    (extent : Extents) {code stack : Region} (l : Layout r m b extent code stack) :
    (pathInstructions p (r.path m b)).length ≤ 46 * 65535 + 20 := by
  apply pathLength
  intro visits eq
  by_cases small : r.capacity m b < 32
  · rw [Read.path, if_pos small] at eq
    cases eq
  by_cases bad : 20 < (r.cid m b.cid).size
  · rw [Read.path, if_neg small, if_pos bad] at eq
    cases eq
  rw [Read.path, if_neg small, if_neg bad] at eq
  have same := Path.lookup.inj eq
  rw [← same]
  have max := checksLength (r.query m b) (r.slots m b)
  have slots : (r.slots m b).length = r.count m b := by simp [Read.slots]
  rw [slots] at max
  exact Nat.lt_of_le_of_lt max l.count

theorem Read.lookupPath {r : Read memory} {m : memory} {b : Buffers} {visits : List Check}
    (h : r.path m b = .lookup visits) :
    32 ≤ r.capacity m b ∧
      visits = checks (r.query m b) (r.slots m b) := by
  by_cases small : r.capacity m b < 32
  · rw [Read.path, if_pos small] at h
    cases h
  by_cases bad : 20 < (r.cid m b.cid).size
  · rw [Read.path, if_neg small, if_pos bad] at h
    cases h
  rw [Read.path, if_neg small, if_neg bad] at h
  exact ⟨by omega, (Path.lookup.inj h).symm⟩

theorem Read.malformedPath {r : Read memory} {m : memory} {b : Buffers}
    (h : r.path m b = .malformed) : 32 ≤ r.capacity m b := by
  by_cases small : r.capacity m b < 32
  · rw [Read.path, if_pos small] at h
    cases h
  exact Nat.le_of_not_gt small

theorem Read.checkCount {r : Read memory} {m : memory} {b : Buffers} {visits : List Check}
    (h : r.path m b = .lookup visits) : visits.length ≤ r.count m b := by
  rw [(Read.lookupPath h).2]
  simpa [Read.slots] using checksLength (r.query m b) (r.slots m b)

private theorem slotEvent (b : Buffers) (i : Nat) (c : Check) (e : Event)
    (inSlot : e ∈ slotEvents b i c) :
    (∃ off width, off + width ≤ ConnAt.stride ∧ 0 < width ∧
      e = ⟨.read,slotAddress b ConnAt.tableOffset i + BitVec.ofNat 64 off,width⟩) ∨
    (∃ off, off + 8 ≤ 32 ∧ e = ⟨.read,b.cid + BitVec.ofNat 64 off,8⟩) ∨
    (∃ off, off + 8 ≤ 32 ∧ e = ⟨.read,b.address + BitVec.ofNat 64 off,8⟩) := by
  unfold slotEvents at inSlot
  obtain ⟨events, taken, seen⟩ := List.mem_flatten.mp inSlot
  have observed := List.mem_of_mem_take taken
  simp only [List.mem_cons, List.not_mem_nil, or_false] at observed
  rcases observed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  · left; exact ⟨4,4,by decide,by decide,seen⟩
  · left; exact ⟨16,8,by decide,by decide,seen⟩
  · left; exact ⟨8,8,by decide,by decide,seen⟩
  · left; exact ⟨32,8,by decide,by decide,seen⟩
  · left; exact ⟨232,8,by decide,by decide,seen⟩
  · rcases seen with e | e
    · exact Or.inr (Or.inl ⟨8,by decide,e⟩)
    · exact Or.inl ⟨240,8,by decide,by decide,e⟩
  · rcases seen with e | e
    · exact Or.inr (Or.inl ⟨16,by decide,e⟩)
    · exact Or.inl ⟨248,8,by decide,by decide,e⟩
  · rcases seen with e | e
    · exact Or.inr (Or.inl ⟨24,by decide,e⟩)
    · exact Or.inl ⟨256,8,by decide,by decide,e⟩
  · rcases seen with e | e
    · exact Or.inr (Or.inr ⟨0,by decide,by simpa using e⟩)
    · exact Or.inl ⟨40,8,by decide,by decide,e⟩
  · rcases seen with e | e
    · exact Or.inr (Or.inr ⟨8,by decide,e⟩)
    · exact Or.inl ⟨48,8,by decide,by decide,e⟩
  · rcases seen with e | e
    · exact Or.inr (Or.inr ⟨16,by decide,e⟩)
    · exact Or.inl ⟨56,8,by decide,by decide,e⟩
  · rcases seen with e | e
    · exact Or.inr (Or.inr ⟨24,by decide,e⟩)
    · exact Or.inl ⟨64,8,by decide,by decide,e⟩

theorem dataFootprint (p : Profile) (k : Public) (r : Read memory) (m : memory)
    (extent : Extents) (l : Layout r m k.buffers extent
      ⟨k.entry,(image p).length⟩ ⟨k.stack,p.stack⟩)
    (path : r.path m k.buffers = k.path) :
    ∀ e ∈ dataEvents p k, match e.kind with
      | .read => (∃ region ∈ k.buffers.inputRegions extent, Fits region e) ∨
          Fits ⟨k.stack,p.stack⟩ e
      | .write => Fits k.buffers.outputRegion e
      | .fetch => False := by
  let b := k.buffers
  have read (reg : Region) (member : reg ∈ b.inputRegions extent) (off width : Nat)
      (positive : 0 < width) (within : off + width ≤ reg.size) :
      ∃ region ∈ b.inputRegions extent, Fits region ⟨.read,reg.base + BitVec.ofNat 64 off,width⟩ :=
    ⟨reg,member,offsetFits reg (l.valid reg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)))) off width positive within .read⟩
  have capMember : (⟨b.capacity,8⟩ : Region) ∈ b.inputRegions extent := by simp [Buffers.inputRegions]
  have cidMember : (⟨b.cid,extent.cid⟩ : Region) ∈ b.inputRegions extent := by simp [Buffers.inputRegions]
  have addrMember : (⟨b.address,32⟩ : Region) ∈ b.inputRegions extent := by simp [Buffers.inputRegions]
  have nodeMember : (⟨b.node,extent.node⟩ : Region) ∈ b.inputRegions extent := by simp [Buffers.inputRegions]
  have sockMember : (⟨b.socket,8⟩ : Region) ∈ b.inputRegions extent := by simp [Buffers.inputRegions]
  have header : 928 ≤ extent.node := by
    have h := l.tableFits
    rw [l.table] at h
    unfold ConnAt.slotOffset ConnAt.tableOffset ConnAt.stride at h
    omega
  have capFit : ∃ region ∈ b.inputRegions extent, Fits region ⟨.read,b.capacity,8⟩ := by
    simpa using read _ capMember 0 8 (by decide) (show 0 + 8 ≤ 8 by decide)
  have lenFit (room : 32 ≤ extent.cid) :
      ∃ region ∈ b.inputRegions extent, Fits region ⟨.read,b.cid,8⟩ := by
    simpa using read _ cidMember 0 8 (by decide) (show 0 + 8 ≤ extent.cid by omega)
  have sockFit : ∃ region ∈ b.inputRegions extent, Fits region ⟨.read,b.socket,8⟩ := by
    simpa using read _ sockMember 0 8 (by decide) (show 0 + 8 ≤ 8 by decide)
  have outputFit : Fits b.outputRegion ⟨.write,b.output,8⟩ := by
    have v := l.valid k.buffers.outputRegion (by simp)
    simpa [Buffers.outputRegion] using offsetFits b.outputRegion v 0 8 (by decide) (show 0 + 8 ≤ 8 by decide) .write
  have returnFit (e : Event) (h : e ∈ (if p.stack = 8 then [⟨.read,k.stack,8⟩] else [])) :
      e.kind = .read ∧ Fits ⟨k.stack,p.stack⟩ e := by
    split at h
    · rename_i hstack
      simp only [List.mem_singleton] at h
      subst e
      have v := l.valid ⟨k.stack,p.stack⟩ (by simp)
      have bound : 0 + 8 ≤ p.stack := by omega
      exact ⟨rfl,by simpa using offsetFits _ v 0 8 (by decide) bound .read⟩
    · simp at h
  intro e reached
  cases result : k.path with
  | tooSmall =>
    simp only [dataEvents,result,List.cons_append,List.nil_append,List.mem_cons] at reached
    rcases reached with rfl | tail
    · exact Or.inl capFit
    · obtain ⟨kind, fit⟩ := returnFit e tail
      rw [kind]
      exact Or.inr fit
  | malformed =>
    have room := Nat.le_trans (Read.malformedPath (path.trans result)) l.capacity
    simp only [dataEvents,result,List.cons_append,List.nil_append,List.mem_cons] at reached
    rcases reached with rfl | rfl | rfl | tail
    · exact Or.inl capFit
    · exact Or.inl (lenFit room)
    · exact outputFit
    · obtain ⟨kind, fit⟩ := returnFit e tail
      rw [kind]
      exact Or.inr fit
  | lookup visits =>
    have lookup := path.trans result
    have room := Nat.le_trans (Read.lookupPath lookup).1 l.capacity
    simp only [dataEvents,result,List.cons_append,List.nil_append,List.mem_cons,List.mem_append] at reached
    rcases reached with rfl | rfl | rfl | rfl | rfl | ((seen | rfl | empty) | tail)
    · exact Or.inl capFit
    · exact Or.inl (lenFit room)
    · exact Or.inl (read _ nodeMember 920 8 (by decide) (show 920 + 8 ≤ extent.node by omega))
    · exact Or.inl (read _ nodeMember 912 8 (by decide) (show 912 + 8 ≤ extent.node by omega))
    · exact Or.inl sockFit
    · obtain ⟨⟨c,i⟩,index,seen⟩ := List.mem_flatMap.mp seen
      obtain ⟨j,bound,elem⟩ := List.mem_iff_getElem.mp index
      have atIndex : i = j := by
        have pair := congrArg Prod.snd elem
        simpa [List.getElem_zipIdx] using pair.symm
      have limit : i < r.count m b := by
        rw [atIndex]
        exact Nat.lt_of_lt_of_le (by simpa using bound) (Read.checkCount lookup)
      rcases slotEvent b i c e seen with node | cid | address
      · obtain ⟨off,width,within,positive,rfl⟩ := node
        rw [slotAdd]
        exact Or.inl (read _ nodeMember _ _ positive (slotFits r m b extent l i off width limit within))
      · obtain ⟨off,within,rfl⟩ := cid
        exact Or.inl (read _ cidMember _ 8 (by decide) (Nat.le_trans within room))
      · obtain ⟨off,within,rfl⟩ := address
        exact Or.inl (read _ addrMember _ 8 (by decide) within)
    · exact outputFit
    · simp at empty
    · obtain ⟨kind, fit⟩ := returnFit e tail
      rw [kind]
      exact Or.inr fit

theorem footprint (p : Profile) (k : Public) (r : Read memory) (m : memory) (extent : Extents)
    (l : Layout r m k.buffers extent ⟨k.entry,(image p).length⟩ ⟨k.stack,p.stack⟩)
    (path : r.path m k.buffers = k.path) :
    Footprint p k extent (trace p k) :=
  ⟨fetchFootprint p k (l.valid _ (by simp)), dataFootprint p k r m extent l path⟩

end Quic.ConnFindODCID.Registered
