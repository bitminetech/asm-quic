import Proofs.QuicDerIntPutARM64Copy

set_option maxHeartbeats 5000000

namespace Quic.DerIntPut.ARM64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

theorem traceParts (p : Public) :
    traceArm p =
      [event p.entry 0] ++ skipTrace p p.skip ++ scanExitTrace p ++ headerTrace p ++
      copyTrace p (32-p.skip) ++ sites p.entry [112, 116] := by
  simp only [traceArm, skipTrace, skipStepTrace, scanExitTrace, headerTrace, copyTrace,
    sites, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_assoc]
  rfl

def SafeAccess (os : OS) (p : Public) (e : Access) : Prop :=
  (region p.entry 120).Contains e.pc ∧ AllowsRead os.profile p e.read ∧
    AllowsWrite p e.write ∧ e.pc ∈ ordinary p.entry

theorem safeEvent (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (idx : Nat) (hidx : idx < 30) (rd wr : Option (Address × Nat))
    (hread : AllowsRead os.profile p rd) (hwrite : AllowsWrite p wr) :
    SafeAccess os p (event p.entry (4*idx) rd wr) := by
  have hv : (region p.entry 120).Valid := by cases os <;> exact g.codeValid
  have hregion := contains_address hv (show 4*idx < 120 by omega)
  exact ⟨hregion, hread, hwrite, List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩⟩

theorem safeSites (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (ns : List Nat) (hn : ∀ b ∈ ns, b % 4 = 0 ∧ b < 120) (e : Access)
    (he : e ∈ sites p.entry ns) : SafeAccess os p e := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  obtain ⟨aligned, bound⟩ := hn k hk
  have eq : 4 * (k / 4) = k := by omega
  rw [← eq]
  exact safeEvent os p g (k/4) (by omega) none none trivial trivial

theorem safeRead (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (ix : Nat) (hix : ix < 30) (i : Nat) (hi : i < 32) :
    SafeAccess os p (readAt p.entry (4*ix) (address p.src i) 1) :=
  safeEvent os p g ix hix _ _ (Or.inl (fits_address g.sourceValid hi (by omega))) trivial

theorem safeWrite (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (ix : Nat) (hix : ix < 30) (i : Nat) (hi : i < 35) :
    SafeAccess os p (writeAt p.entry (4*ix) (address p.dst i) 1) :=
  safeEvent os p g ix hix _ _ trivial (Or.inl (fits_address g.destinationValid hi (by omega)))

theorem safeWritten (os : OS) (p : Public) (g : EntryGeometry os.profile p) :
    SafeAccess os p (writeAt p.entry 84 p.written 8) :=
  safeEvent os p g 21 (by decide) _ _ trivial (Or.inr (by unfold Inside region; simp))

theorem safeSkipStep (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (i : Nat) (hi : i < 32) (e : Access) (he : e ∈ skipStepTrace p.entry (address p.src i)) :
    SafeAccess os p e := by
  simp only [skipStepTrace, List.mem_cons] at he
  rcases he with rfl | rest
  · exact safeRead os p g 1 (by decide) i hi
  · exact safeSites os p g _ (by decide) _ rest

theorem safeCopyStep (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (i : Nat) (hi : i < 32 - p.skip) (e : Access) (he : e ∈ copyStepTrace p i) :
    SafeAccess os p e := by
  simp only [copyStepTrace, List.cons_append, List.nil_append, List.mem_cons] at he
  rcases he with rfl | rfl | rest
  · exact safeRead os p g 22 (by decide) (p.skip+i) (by omega)
  · have hp := prefixSize_bound p
    exact safeWrite os p g 23 (by decide) (p.prefixSize+i) (by omega)
  · exact safeSites os p g _ (by decide) _ rest

theorem traceSafe (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (hk : p.skip < 32) (e : Access) (he : e ∈ traceArm p) : SafeAccess os p e := by
  rw [traceParts] at he
  simp only [List.mem_append, List.mem_singleton] at he
  rcases he with (((((rfl | trim) | tail) | header) | copy) | endAt)
  · exact safeEvent os p g 0 (by decide) none none trivial trivial
  · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp trim
    exact safeSkipStep os p g i (by have := List.mem_range.mp hi; omega) _ hm
  · simp only [scanExitTrace, List.mem_cons] at tail
    rcases tail with rfl | tests
    · exact safeRead os p g 1 (by decide) p.skip hk
    · by_cases last : p.skip = 31
      · simp only [last, if_true, List.append_nil] at tests
        exact safeSites os p g _ (by decide) _ tests
      · simp only [last, if_false] at tests
        exact safeSites os p g _ (by decide) _ tests
  · simp only [headerTrace, List.mem_append, List.mem_singleton] at header
    rcases header with ((((tag | rfl) | init) | pad) | length)
    · exact safeSites os p g _ (by decide) _ tag
    · exact safeWrite os p g 9 (by decide) 0 (by decide)
    · exact safeSites os p g _ (by decide) _ init
    · by_cases sign : p.pad = true
      · simp only [sign, if_true, List.mem_cons, List.not_mem_nil, or_false] at pad
        rcases pad with rfl | rfl | rfl | rfl | rfl
        · exact safeWrite os p g 13 (by decide) 2 (by decide)
        · exact safeEvent os p g 14 (by decide) none none trivial trivial
        · exact safeWrite os p g 15 (by decide) 1 (by decide)
        · exact safeEvent os p g 16 (by decide) none none trivial trivial
        · exact safeEvent os p g 17 (by decide) none none trivial trivial
      · have neg : p.pad = false := by generalize heq : p.pad = b at *; cases b <;> simp_all
        simp only [neg, Bool.false_eq_true, if_false, List.mem_cons, List.not_mem_nil, or_false] at pad
        rcases pad with rfl | rfl
        · exact safeWrite os p g 18 (by decide) 1 (by decide)
        · exact safeEvent os p g 19 (by decide) none none trivial trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at length
      rcases length with rfl | rfl
      · exact safeEvent os p g 20 (by decide) none none trivial trivial
      · exact safeWritten os p g
  · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp copy
    exact safeCopyStep os p g i (List.mem_range.mp hi) _ hm
  · exact safeSites os p g _ (by decide) _ endAt

theorem traceBound (p : Public) (hs : p.skip < 32) : (traceArm p).length ≤ 272 := by
  rw [traceParts]
  have flat (n k : Nat) (f : Nat → List Access) (h : ∀ i, (f i).length = k) :
      ((List.range n).flatMap f).length = n*k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, h,
        Nat.succ_mul]
  have sl : (skipTrace p p.skip).length = p.skip * 7 := flat _ _ _ (by intro i; rfl)
  have cl : (copyTrace p (32-p.skip)).length = (32-p.skip) * 6 := flat _ _ _ (by intro i; rfl)
  have el : (scanExitTrace p).length ≤ 4 := by
    simp only [scanExitTrace, sites, List.length_cons, List.length_map, List.length_append,
      List.length_nil]
    split <;> simp
  have hl : (headerTrace p).length ≤ 12 := by
    unfold headerTrace
    split <;> simp [sites]
  simp only [List.length_append, List.length_cons, List.length_nil, sl, cl]
  change 1 + p.skip * 7 + (scanExitTrace p).length + (headerTrace p).length +
    (32-p.skip)*6 + 2 ≤ 272
  omega

end Quic.DerIntPut.ARM64
