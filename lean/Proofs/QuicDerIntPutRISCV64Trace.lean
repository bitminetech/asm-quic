import Proofs.QuicDerIntPutRISCV64Copy

set_option maxHeartbeats 5000000

namespace Quic.DerIntPut.RISCV64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

theorem traceParts (p : Public) :
    traceRV p =
      Quic.DerIntPut.sites p.entry [0,4] ++ trimTrace p p.skip ++ scanExitTrace p ++ headerTrace p ++
      copyTrace p (32-p.skip) ++ Quic.DerIntPut.sites p.entry [78,80] := by
  simp only [traceRV, trimTrace, scanExitTrace, headerTrace, copyTrace,
    Quic.DerIntPut.sites, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_assoc]
  rfl

def SafeAccess (p : Public) (e : Access) : Prop :=
  (region p.entry 84).Contains e.pc ∧ AllowsRead .linuxRV p e.read ∧
    AllowsWrite p e.write ∧ e.pc ∈ sites.map (address p.entry)

theorem safeEvent (p : Public) (g : EntryGeometry .linuxRV p)
    (pc : Nat) (member : pc ∈ sites) (rd wr : Option (Address × Nat))
    (hread : AllowsRead .linuxRV p rd) (hwrite : AllowsWrite p wr) :
    SafeAccess p (event p.entry pc rd wr) := by
  have hv : (region p.entry 84).Valid := g.codeValid
  have bound := (by decide : ∀ j ∈ sites, j < 84) pc member
  exact ⟨contains_address hv bound, hread, hwrite, List.mem_map.mpr ⟨pc, member, rfl⟩⟩

theorem safeSites (p : Public) (g : EntryGeometry .linuxRV p)
    (ns : List Nat) (hn : ∀ b ∈ ns, b ∈ sites) (e : Access)
    (he : e ∈ Quic.DerIntPut.sites p.entry ns) : SafeAccess p e := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
  exact safeEvent p g k (hn k hk) none none trivial trivial

theorem safeRead (p : Public) (g : EntryGeometry .linuxRV p)
    (pc : Nat) (member : pc ∈ sites) (i : Nat) (hi : i < 32) :
    SafeAccess p (readAt p.entry pc (address p.src i) 1) :=
  safeEvent p g pc member _ _ (Or.inl (fits_address g.sourceValid hi (by omega))) trivial

theorem safeWrite (p : Public) (g : EntryGeometry .linuxRV p)
    (pc : Nat) (member : pc ∈ sites) (i : Nat) (hi : i < 35) :
    SafeAccess p (writeAt p.entry pc (address p.dst i) 1) :=
  safeEvent p g pc member _ _ trivial (Or.inl (fits_address g.destinationValid hi (by omega)))

theorem safeWritten (p : Public) (g : EntryGeometry .linuxRV p) :
    SafeAccess p (writeAt p.entry 60 p.written 8) :=
  safeEvent p g 60 (by decide) _ _ trivial (Or.inr (by unfold Inside region; simp))

theorem safeSkipStep (p : Public) (g : EntryGeometry .linuxRV p)
    (i : Nat) (hi : i < 32) (e : Access) (he : e ∈ trimStepTrace p i) :
    SafeAccess p e := by
  simp only [trimStepTrace, List.mem_cons] at he
  rcases he with rfl | rest
  · exact safeRead p g 6 (by decide) i hi
  · exact safeSites p g _ (by decide) _ rest

theorem safeCopyStep (p : Public) (g : EntryGeometry .linuxRV p)
    (i : Nat) (hi : i < 32 - p.skip) (e : Access) (he : e ∈ copyStepTrace p i) :
    SafeAccess p e := by
  simp only [copyStepTrace, List.cons_append, List.nil_append, List.mem_cons] at he
  rcases he with rfl | rfl | rest
  · exact safeRead p g 62 (by decide) (p.skip + i) (by omega)
  · have hp := prefixSize_bound p
    exact safeWrite p g 66 (by decide) (p.prefixSize + i) (by omega)
  · exact safeSites p g _ (by decide) _ rest

theorem traceSafe (p : Public) (g : EntryGeometry .linuxRV p)
    (hk : p.skip < 32) (e : Access) (he : e ∈ traceRV p) : SafeAccess p e := by
  rw [traceParts] at he
  simp only [List.mem_append] at he
  rcases he with (((((start | trim) | tail) | header) | copy) | endAt)
  · exact safeSites p g _ (by decide) _ start
  · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp trim
    exact safeSkipStep p g i (by have := List.mem_range.mp hi; omega) _ hm
  · simp only [scanExitTrace, List.mem_cons] at tail
    rcases tail with rfl | tests
    · exact safeRead p g 6 (by decide) p.skip hk
    · by_cases last : p.skip = 31
      · simp only [last, if_true, List.append_nil] at tests
        exact safeSites p g _ (by decide) _ tests
      · simp only [last, if_false] at tests
        exact safeSites p g _ (by decide) _ tests
  · simp only [headerTrace, List.mem_append] at header
    rcases header with (((tag | init) | pad) | length)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at tag
      rcases tag with rfl | rfl
      · exact safeEvent p g 22 (by decide) none none trivial trivial
      · exact safeWrite p g 24 (by decide) 0 (by decide)
    · exact safeSites p g _ (by decide) _ init
    · by_cases sign : p.pad = true
      · simp only [sign, if_true, List.mem_cons, List.not_mem_nil, or_false] at pad
        rcases pad with rfl | rfl | rfl | rfl | rfl
        · exact safeWrite p g 38 (by decide) 2 (by decide)
        · exact safeEvent p g 42 (by decide) none none trivial trivial
        · exact safeWrite p g 44 (by decide) 1 (by decide)
        · exact safeEvent p g 48 (by decide) none none trivial trivial
        · exact safeEvent p g 50 (by decide) none none trivial trivial
      · simp [sign] at pad
        rcases pad with rfl | rfl
        · exact safeWrite p g 52 (by decide) 1 (by decide)
        · exact safeEvent p g 56 (by decide) none none trivial trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at length
      rcases length with rfl | rfl
      · exact safeEvent p g 58 (by decide) none none trivial trivial
      · exact safeWritten p g
  · obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp copy
    exact safeCopyStep p g i (List.mem_range.mp hi) _ hm
  · exact safeSites p g _ (by decide) _ endAt

theorem traceBound (p : Public) (hs : p.skip < 32) : (traceRV p).length ≤ 272 := by
  rw [traceParts]
  have flat (n k : Nat) (f : Nat → List Access) (h : ∀ i, (f i).length = k) :
      ((List.range n).flatMap f).length = n*k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton, h,
        Nat.succ_mul]
  have sl : (trimTrace p p.skip).length = p.skip * 6 := flat _ _ _ (by intro i; rfl)
  have cl : (copyTrace p (32-p.skip)).length = (32-p.skip) * 6 := flat _ _ _ (by intro i; rfl)
  have el : (scanExitTrace p).length ≤ 3 := by
    simp only [scanExitTrace, Quic.DerIntPut.sites, List.length_cons, List.length_map, List.length_append,
      List.length_nil]
    split <;> simp
  have hl : (headerTrace p).length ≤ 12 := by
    unfold headerTrace
    split <;> simp [Quic.DerIntPut.sites]
  simp only [List.length_append, sl, cl]
  change 2 + p.skip * 6 + (scanExitTrace p).length + (headerTrace p).length +
    (32-p.skip)*6 + 2 ≤ 272
  omega

end Quic.DerIntPut.RISCV64
