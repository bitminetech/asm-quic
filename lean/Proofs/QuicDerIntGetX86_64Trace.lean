import Proofs.QuicDerIntGetX86_64Setup
import Proofs.QuicDerIntGetX86_64Return

set_option maxHeartbeats 5000000

namespace Quic.DerIntGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load Profile)

def traceX86 (p : Public) : List Access :=
  (prefixSites (path p)).map (prefixEvent p) ++
  match path p with
  | .needNext | .needMagnitude => finishTrace p 60
  | .accepted _ => setupTrace p ++ loopTrace (zeroTrace p) 0 p.zeroCount ++
      loopTrace (copyTrace p) 0 p.copyCount ++ finishTrace p 55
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

theorem prefixBound (p : Path) (i : Nat) (hi : i ∈ prefixSites p) : i < 36 := by
  cases p with
  | accepted b => cases b <;> simp [prefixSites] at hi <;> omega
  | _ => simp [prefixSites] at hi <;> omega

theorem prefixData (route : Path) (i j : Nat) (hi : i ∈ prefixSites route)
    (hj : (i = 12 ∧ j = 0) ∨ (i = 14 ∧ j = 1) ∨ (i = 23 ∧ j = 2) ∨ (i = 30 ∧ j = 3)) :
    j < route.readCount := by
  cases route with
  | accepted b => cases b <;> simp [prefixSites, Path.readCount] at hi ⊢ <;> omega
  | _ => simp [prefixSites, Path.readCount] at hi ⊢ <;> omega

theorem prefixLength (route : Path) : (prefixSites route).length ≤ 34 := by
  cases route with
  | accepted b => cases b <;> decide
  | _ => decide

def SafeAccess (profile : Profile) (p : Public) (e : Access) :=
  (∃ i, i < 62 ∧ e.pc = instructionSite p.entry i) ∧
  AllowsRead profile p e.read ∧ AllowsWrite p e.write

theorem safePrefix {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 215 p ex) (i : Nat) (hi : i ∈ prefixSites (path p)) :
    SafeAccess profile p (prefixEvent p i) := by
  have ib := prefixBound _ _ hi
  have src (j : Nat) (h : j < (path p).readCount) :
      Inside p.inputRegion (address p.input (p.start+j)) 1 :=
    inside_of_index _ (valid_mono g.declaredInput g.inputValid)
      (by have := path_reads p h; omega) (by decide)
  have bounds (j : Nat) (h : j+8 ≤ 32) : Inside p.boundsRegion (address p.bounds j) 8 :=
    inside_of_index _ g.boundsValid h (by decide)
  have all : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 12 ∨ i = 14 ∨ i = 23 ∨ i = 30 ∨
      (i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 12 ∧ i ≠ 14 ∧ i ≠ 23 ∧ i ≠ 30) := by omega
  rcases all with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|other
  · exact ⟨⟨0, by decide, rfl⟩, .inr (.inl (bounds 16 (by decide))), trivial⟩
  · exact ⟨⟨2, by decide, rfl⟩, .inr (.inl (bounds 24 (by decide))), trivial⟩
  · exact ⟨⟨4, by decide, rfl⟩, .inr (.inl (bounds 8 (by decide))), trivial⟩
  · exact ⟨⟨5, by decide, rfl⟩, .inr (.inl (by simpa [address_zero] using bounds 0 (by decide))), trivial⟩
  · exact ⟨⟨12, by decide, rfl⟩, .inl (src 0 (prefixData _ 12 0 hi (by decide))), trivial⟩
  · exact ⟨⟨14, by decide, rfl⟩, .inl (src 1 (prefixData _ 14 1 hi (by decide))), trivial⟩
  · exact ⟨⟨23, by decide, rfl⟩, .inl (src 2 (prefixData _ 23 2 hi (by decide))), trivial⟩
  · exact ⟨⟨30, by decide, rfl⟩, .inl (src 3 (prefixData _ 30 3 hi (by decide))), trivial⟩
  · unfold prefixEvent
    split <;> rename_i eq <;> first | exact False.elim (by omega) | exact ⟨⟨i, by omega, rfl⟩, trivial, trivial⟩

theorem offsetWithin (i : Nat) (hi : i < 62) : offsets[i]! < 215 := by
  have finite : ∀ j : Fin 62, offsets[j.val]! < 215 := by decide +kernel
  exact finite ⟨i, hi⟩

theorem safeInstruction (profile : Profile) (p : Public) (i : Nat) (hi : i < 62) :
    SafeAccess profile p (event p.entry offsets[i]!) := ⟨⟨i, hi, rfl⟩, trivial, trivial⟩

theorem safeNext {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 215 p ex) (cap : 8 ≤ p.nextCapacity) (i : Nat) (hi : i < 62) :
    SafeAccess profile p (writeAt p.entry offsets[i]! p.next 8) :=
  ⟨⟨i, hi, rfl⟩, trivial, .inl (by
    simpa [address_zero] using inside_of_index p.next
      (valid_mono g.declaredNext g.nextValid) (i := 0) (w := 8) (by simpa using cap) (by decide))⟩

theorem safeFinish (profile : Profile) (p : Public) (i : Nat) (hi : i+1 < 62)
    (stackWidth : profile.stack = 8) (stackValid : (region p.stack profile.stack).Valid) :
    ∀ e ∈ finishTrace p i, SafeAccess profile p e := by
  intro e he
  simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact safeInstruction _ _ i (by omega)
  · refine ⟨⟨i+1, hi, rfl⟩, .inr (.inr ?_), trivial⟩
    simpa [address_zero] using inside_of_index p.stack stackValid
      (i := 0) (w := 8) (by rw [stackWidth]; decide) (by decide)

theorem safeReject {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 215 p ex) (cap : 8 ≤ p.nextCapacity) (stackWidth : profile.stack = 8) :
    ∀ e ∈ rejectTrace p, SafeAccess profile p e := by
  intro e he
  rw [rejectTrace, List.mem_append] at he
  rcases he with he | he
  · simp only [List.mem_singleton] at he
    subst e
    exact safeNext g cap 57 (by decide)
  · exact safeFinish _ _ 58 (by decide) stackWidth g.stackValid e he

theorem safeSetup {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 215 p ex) (cap : 8 ≤ p.nextCapacity) :
    ∀ e ∈ setupTrace p, SafeAccess profile p e := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  by_cases store : i = 37
  · subst i
    exact safeNext g cap 37 (by decide)
  · simp only [if_neg store]
    apply safeInstruction
    by_cases sign : p.lengthOctet = 33 <;> simp [setupSites, sign] at hi <;> omega

theorem safeZero {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 215 p ex) (cap : 32 ≤ p.magnitudeCapacity)
    (i : Nat) (hi : i < 32) :
    ∀ e ∈ zeroTrace p i, SafeAccess profile p e := by
  intro e he
  simp [zeroTrace] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨⟨45, by decide, rfl⟩, trivial,
      .inr (inside_of_index _ (valid_mono g.declaredMagnitude g.magnitudeValid) (by omega) (by decide))⟩
  · exact safeInstruction _ _ 46 (by decide)
  · exact safeInstruction _ _ 47 (by decide)
  · exact safeInstruction _ _ 48 (by decide)

theorem safeCopy {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 215 p ex) (cap : 32 ≤ p.magnitudeCapacity)
    (i : Nat) (hr : p.copyOffset+i < p.count) (hw : p.zeroCount+i < 32) :
    ∀ e ∈ copyTrace p i, SafeAccess profile p e := by
  intro e he
  simp [copyTrace] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨49, by decide, rfl⟩,
      .inl (inside_of_index _ (valid_mono g.declaredInput g.inputValid) (by omega) (by decide)), trivial⟩
  · exact ⟨⟨50, by decide, rfl⟩, trivial,
      .inr (inside_of_index _ (valid_mono g.declaredMagnitude g.magnitudeValid) (by omega) (by decide))⟩
  · exact safeInstruction _ _ 51 (by decide)
  · exact safeInstruction _ _ 52 (by decide)
  · exact safeInstruction _ _ 53 (by decide)
  · exact safeInstruction _ _ 54 (by decide)

theorem traceSafe {profile : Profile} {p : Public} {ex : Extents}
    (g : Geometry profile 215 p ex) (stackWidth : profile.stack = 8) : ∀ e ∈ traceX86 p, SafeAccess profile p e := by
  intro e he
  rw [traceX86, List.mem_append] at he
  rcases he with hpre | htail
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hpre
    exact safePrefix g i hi
  · cases eq : path p with
    | needNext | needMagnitude =>
      rw [eq] at htail
      exact safeFinish _ _ 60 (by decide) stackWidth g.stackValid e htail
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
      · exact safeFinish _ _ 55 (by decide) stackWidth g.stackValid e hf
    | _ =>
      apply safeReject g (path_next p (by simp [eq, Path.writesNext])) stackWidth e
      rw [eq] at htail
      exact htail

theorem traceBound (p : Public) : (traceX86 p).length ≤ 256 := by
  have pre := prefixLength (path p)
  unfold traceX86
  simp only [List.length_append, List.length_map]
  cases eq : path p with
  | accepted sgn =>
    obtain ⟨_, _, _, _, zh, _, _⟩ := path_accept p sgn eq
    simp only [List.length_append, loopTrace_length (zeroTrace p) _ _ 4 (fun _ => rfl),
      loopTrace_length (copyTrace p) _ _ 6 (fun _ => rfl)]
    rw [eq] at pre
    have setup : (setupTrace p).length ≤ 10 := by
      by_cases sign : p.lengthOctet = 33 <;> simp [setupTrace, setupSites, sign]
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

end Quic.DerIntGet.X86_64
