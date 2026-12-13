import Proofs.QuicDerIntGetRISCV64Loops

set_option maxHeartbeats 5000000

namespace Quic.DerIntGet.RISCV64
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load Profile)

def finishTrace (p : Public) (i : Nat) : List Access :=
  [event p.entry i, event p.entry (i+4)]

def rejectTrace (p : Public) : List Access :=
  [writeAt p.entry 224 p.next 8, event p.entry 228, event p.entry 232]

def traceRV (p : Public) : List Access :=
  (prefixSites (path p)).map (prefixEvent p) ++
  match path p with
  | .needNext | .needMagnitude => finishTrace p 236
  | .accepted _ => setupTrace p ++ loopTrace (zeroTrace p) 0 p.zeroCount ++
      loopTrace (copyTrace p) 0 p.copyCount ++ finishTrace p 216
  | _ => rejectTrace p

theorem loopTrace_mem (f : Nat → List Access) (i n : Nat) (e : Access)
    (he : e ∈ loopTrace f i n) : ∃ j, i ≤ j ∧ j < i+n ∧ e ∈ f j := by
  induction n generalizing i with
  | zero => simp [loopTrace] at he
  | succ n ih =>
    rw [loopTrace, List.mem_append] at he
    rcases he with he | he
    · exact ⟨i, by omega, by omega, he⟩
    · obtain ⟨j, hj, jn, je⟩ := ih _ he
      exact ⟨j, by omega, by omega, je⟩

theorem loopTrace_length (f : Nat → List Access) (i n k : Nat) (h : ∀ j, (f j).length = k) :
    (loopTrace f i n).length = n*k := by
  induction n generalizing i with
  | zero => simp [loopTrace]
  | succ n ih => simp [loopTrace, h, ih, Nat.succ_mul, Nat.add_comm]

theorem prefixBound (route : Path) (i : Nat) (hi : i ∈ prefixSites route) : i ∈ sites := by
  have all : (prefixSites route).all (fun j => decide (j ∈ sites)) = true := by
    cases route with
    | accepted b => cases b <;> decide
    | _ => decide
  exact of_decide_eq_true (List.all_eq_true.mp all i hi)

theorem prefixData (route : Path) (i j : Nat) (hi : i ∈ prefixSites route)
    (hj : (i = 52 ∧ j = 0) ∨ (i = 64 ∧ j = 1) ∨ (i = 92 ∧ j = 2) ∨ (i = 116 ∧ j = 3)) :
    j < route.readCount := by
  let checked := fun k => decide ((k = 52 → 0 < route.readCount) ∧
    (k = 64 → 1 < route.readCount) ∧ (k = 92 → 2 < route.readCount) ∧
    (k = 116 → 3 < route.readCount))
  have all : (prefixSites route).all checked = true := by
    cases route with
    | accepted b => cases b <;> decide
    | _ => decide
  have one := of_decide_eq_true (List.all_eq_true.mp all i hi)
  change (_ ∧ _ ∧ _ ∧ _) at one
  rcases hj with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact one.1 h
  · exact one.2.1 h
  · exact one.2.2.1 h
  · exact one.2.2.2 h

theorem prefixLength (route : Path) : (prefixSites route).length ≤ 34 := by
  cases route with
  | accepted b => cases b <;> decide
  | _ => decide

def SafeAccess (profile : Profile) (p : Public) (e : Access) :=
  (∃ i ∈ sites, e.pc = address p.entry i) ∧
  AllowsRead profile p e.read ∧ AllowsWrite p e.write

theorem safePrefix {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 244 p ex) (i : Nat) (hi : i ∈ prefixSites (path p)) :
    SafeAccess profile p (prefixEvent p i) := by
  have ib := prefixBound _ _ hi
  have src (j : Nat) (h : j < (path p).readCount) :
      Inside p.inputRegion (address p.input (p.start+j)) 1 :=
    inside_of_index _ (valid_mono g.declaredInput g.inputValid)
      (by have := path_reads p h; omega) (by decide)
  have bounds (j : Nat) (h : j+8 ≤ 32) : Inside p.boundsRegion (address p.bounds j) 8 :=
    inside_of_index _ g.boundsValid h (by decide)
  have all : i = 0 ∨ i = 12 ∨ i = 24 ∨ i = 28 ∨ i = 52 ∨ i = 64 ∨ i = 92 ∨ i = 116 ∨
      (i ≠ 0 ∧ i ≠ 12 ∧ i ≠ 24 ∧ i ≠ 28 ∧ i ≠ 52 ∧ i ≠ 64 ∧ i ≠ 92 ∧ i ≠ 116) := by omega
  rcases all with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|other
  · exact ⟨⟨0, ib, rfl⟩, .inr (.inl (bounds 16 (by decide))), trivial⟩
  · exact ⟨⟨12, ib, rfl⟩, .inr (.inl (bounds 24 (by decide))), trivial⟩
  · exact ⟨⟨24, ib, rfl⟩, .inr (.inl (bounds 8 (by decide))), trivial⟩
  · exact ⟨⟨28, ib, rfl⟩, .inr (.inl (bounds 0 (by decide))), trivial⟩
  · exact ⟨⟨52, ib, rfl⟩, .inl (src 0 (prefixData _ 52 0 hi (by decide))), trivial⟩
  · exact ⟨⟨64, ib, rfl⟩, .inl (src 1 (prefixData _ 64 1 hi (by decide))), trivial⟩
  · exact ⟨⟨92, ib, rfl⟩, .inl (src 2 (prefixData _ 92 2 hi (by decide))), trivial⟩
  · exact ⟨⟨116, ib, rfl⟩, .inl (src 3 (prefixData _ 116 3 hi (by decide))), trivial⟩
  · unfold prefixEvent
    split <;> rename_i eq <;> first | exact False.elim (by omega) | exact ⟨⟨i, ib, rfl⟩, trivial, trivial⟩

theorem safeInstruction (profile : Profile) (p : Public) (i : Nat) (hi : i ∈ sites) :
    SafeAccess profile p (event p.entry i) := ⟨⟨i, hi, rfl⟩, trivial, trivial⟩

theorem safeNext {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 244 p ex) (cap : 8 ≤ p.nextCapacity) (i : Nat) (hi : i ∈ sites) :
    SafeAccess profile p (writeAt p.entry i p.next 8) :=
  ⟨⟨i, hi, rfl⟩, trivial, .inl (by
    simpa [address_zero] using inside_of_index p.next
      (valid_mono g.declaredNext g.nextValid) (i := 0) (w := 8) (by simpa using cap) (by decide))⟩

theorem safeFinish (profile : Profile) (p : Public) (i : Nat) (hi : i ∈ sites) (hj : i+4 ∈ sites) :
    ∀ e ∈ finishTrace p i, SafeAccess profile p e := by
  intro e he
  simp [finishTrace] at he
  rcases he with rfl | rfl
  · exact safeInstruction _ _ i hi
  · exact safeInstruction _ _ (i+4) hj

theorem safeReject {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 244 p ex) (cap : 8 ≤ p.nextCapacity) :
    ∀ e ∈ rejectTrace p, SafeAccess profile p e := by
  intro e he
  simp [rejectTrace] at he
  rcases he with rfl | rfl | rfl
  · exact safeNext g cap 224 (by decide)
  · exact safeInstruction _ _ 228 (by decide)
  · exact safeInstruction _ _ 232 (by decide)

theorem safeSetup {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 244 p ex) (cap : 8 ≤ p.nextCapacity) :
    ∀ e ∈ setupTrace p, SafeAccess profile p e := by
  intro e he
  by_cases pad : p.lengthOctet = 33
  · simp [setupTrace, pad] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact safeNext g cap 144 (by decide) | exact safeInstruction _ _ _ (by decide)
  · simp [setupTrace, pad] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact safeNext g cap 144 (by decide) | exact safeInstruction _ _ _ (by decide)

theorem safeZero {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 244 p ex) (cap : 32 ≤ p.magnitudeCapacity)
    (i : Nat) (hi : i < 32) :
    ∀ e ∈ zeroTrace p i, SafeAccess profile p e := by
  intro e he
  simp [zeroTrace] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨⟨176, by decide, rfl⟩, trivial,
      .inr (inside_of_index _ (valid_mono g.declaredMagnitude g.magnitudeValid) (by omega) (by decide))⟩
  · exact safeInstruction _ _ 180 (by decide)
  · exact safeInstruction _ _ 184 (by decide)
  · exact safeInstruction _ _ 188 (by decide)

theorem safeCopy {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 244 p ex) (cap : 32 ≤ p.magnitudeCapacity)
    (i : Nat) (hr : p.copyOffset + i < p.count) (hw : p.zeroCount + i < 32) :
    ∀ e ∈ copyTrace p i, SafeAccess profile p e := by
  intro e he
  simp [copyTrace] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨192, by decide, rfl⟩,
      .inl (inside_of_index _ (valid_mono g.declaredInput g.inputValid) (by omega) (by decide)), trivial⟩
  · exact ⟨⟨196, by decide, rfl⟩, trivial,
      .inr (inside_of_index _ (valid_mono g.declaredMagnitude g.magnitudeValid) (by omega) (by decide))⟩
  · exact safeInstruction _ _ 200 (by decide)
  · exact safeInstruction _ _ 204 (by decide)
  · exact safeInstruction _ _ 208 (by decide)
  · exact safeInstruction _ _ 212 (by decide)

theorem traceSafe {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 244 p ex) : ∀ e ∈ traceRV p, SafeAccess profile p e := by
  intro e he
  rw [traceRV, List.mem_append] at he
  rcases he with hpre | htail
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hpre
    exact safePrefix g i hi
  · cases eq : path p with
    | needNext | needMagnitude =>
      rw [eq] at htail
      exact safeFinish _ _ 236 (by decide) (by decide) e htail
    | accepted sgn =>
      obtain ⟨cap, mag, cp, cpmax, zh, ch, endBound⟩ := path_accept p sgn eq
      rw [eq] at htail
      simp only [List.mem_append] at htail
      rcases htail with ((hsetup | hz) | hc) | hf
      · exact safeSetup g cap e hsetup
      · obtain ⟨i, _, hi, hs⟩ := loopTrace_mem _ _ _ _ hz
        exact safeZero g mag i (by omega) e hs
      · obtain ⟨i, _, hi, hs⟩ := loopTrace_mem _ _ _ _ hc
        exact safeCopy g mag i (by omega) (by omega) e hs
      · exact safeFinish _ _ 216 (by decide) (by decide) e hf
    | _ =>
      apply safeReject g (path_next p (by simp [eq, Path.writesNext])) e
      rw [eq] at htail
      exact htail

theorem traceBound (p : Public) : (traceRV p).length ≤ 256 := by
  have pre := prefixLength (path p)
  unfold traceRV
  simp only [List.length_append, List.length_map]
  cases eq : path p with
  | accepted sgn =>
    obtain ⟨_, _, _, _, zh, _, _⟩ := path_accept p sgn eq
    simp only [List.length_append, loopTrace_length (zeroTrace p) _ _ 4 (fun _ => rfl),
      loopTrace_length (copyTrace p) _ _ 6 (fun _ => rfl)]
    rw [eq] at pre
    have setup : (setupTrace p).length ≤ 10 := by
      by_cases sign : p.lengthOctet = 33 <;> simp [setupTrace, sign]
    change (prefixSites (.accepted sgn)).length + (_ + p.zeroCount*4 + p.copyCount*6 + 2) ≤ 256
    omega
  | needNext | needMagnitude =>
    rw [eq] at pre
    change (prefixSites _).length + 2 ≤ 256
    omega
  | _ =>
    rw [eq] at pre
    change (prefixSites _).length + 3 ≤ 256
    omega

theorem siteBound {i : Nat} (hi : i ∈ sites) : i < 244 := by
  have all : sites.all (fun j => decide (j < 244)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all i hi)

end Quic.DerIntGet.RISCV64
