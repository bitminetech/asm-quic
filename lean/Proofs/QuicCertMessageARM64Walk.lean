import Proofs.QuicCertMessageARM64Scalar

namespace Quic.CertMessage.ARM64

open Arm64 Quic.Baseline

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

abbrev Row := Nat × Access

def bare (b : Word) (i : Nat) : Row := (i, plain b i)
def reading (b : Word) (i : Nat) (a : Word) (n : Nat) : Row := (i, readEvent b i a n)
def writing (b : Word) (i : Nat) (a : Word) (n : Nat) : Row := (i, writeEvent b i a n)

def plan (base : Word) : List Row → CPU → CPU → Prop
  | [], s, t => s = t
  | (i, event) :: tail, s, t =>
    s.pc = site base i ∧ allowed s i ∧
      ((instructions[i]?).map (fun instr => observe instr s)) = some event ∧
      plan base tail (scalar base s i) t

def along (base : Word) (s : CPU) (rows : List Row) : CPU :=
  rows.foldl (fun s row => scalar base s row.1) s

def InScalar (i : Nat) : Prop := i < 47 ∧ (i < 34 ∨ 38 ≤ i)

def Indices (rows : List Row) : Prop := ∀ row ∈ rows, InScalar row.1

def WritesAway (base : Word) (rows : List Row) : Prop :=
  ∀ i e, (i,e) ∈ rows → ∀ a w, e.write = some (a,w) →
    ∀ j < w, ∀ x < 188, atOffset a j ≠ atOffset base x

theorem scalarLive (s : CPU) (i : Nat) (h : InScalar i) :
    (scalar b s i).status = s.status := by
  unfold InScalar at h
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [scalar, State.setPC, State.writeReg64, State.setPState, State.setMem]

theorem scalarFrame (s : CPU) (i : Nat) (h : InScalar i) :
    CoreFrame s (scalar b s i) := by
  unfold InScalar at h
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
    refine ⟨?_, ?_⟩
    · intro q high
      have apart : q ≠ 0#5 ∧ q ≠ 2#5 ∧ q ≠ 4#5 ∧ q ≠ 5#5 ∧ q ≠ 6#5 ∧ q ≠ 7#5 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst q; exact (by decide : ¬ (_ < _)) high)
      simp [scalar, State.setPC, State.writeReg64, State.setPState, State.setMem,
            RegFile.read, RegFile.write, g, apart.1, apart.2.1, apart.2.2.1,
            apart.2.2.2.1, apart.2.2.2.2.1, apart.2.2.2.2.2]
    · simp [scalar, State.setPC, State.writeReg64, State.setPState, State.setMem])

theorem scalarImage (s : CPU) (i : Nat) (h : InScalar i) (img : Image b s.mem)
    (obs : ((instructions[i]?).map (fun instr => observe instr s)) = some e)
    (away : ∀ a w, e.write = some (a,w) → ∀ j < w, ∀ x < 188, atOffset a j ≠ atOffset b x) :
    Image b (scalar b s i).mem := by
  unfold InScalar at h
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [instructions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some,
      Option.some.injEq] at obs
  all_goals try (simpa [scalar, State.setPC, State.writeReg64, State.setPState, State.setMem] using img)
  all_goals
    subst e
    simp only [scalar, State.setPC, State.setMem]
    first
    | refine preserveImage img ?_ _
      intro x h
      have good := away _ _ rfl 0 (by decide) x h
      simpa [observe, evalAddrMode, use, atOffset] using good
    | refine preserveImage64 img ?_ _
      intro j hj x hx
      simpa [observe, evalAddrMode, use, atOffset] using away _ _ rfl j hj x hx

theorem segmentOfPlan (p : plan b rows s t) (indices : Indices rows)
    (away : ∀ i < 47, site b i ≠ resume) (image : Image b s.mem) (live : s.status = .Running)
    (writes : WritesAway b rows) :
    Segment b resume s (rows.map Prod.snd) t ∧ Image b t.mem ∧ t.status = .Running ∧ CoreFrame s t := by
  induction rows generalizing s with
  | nil =>
      have eq : s = t := p
      subst t
      exact ⟨.atEnd _, image, live, .refl _⟩
  | cons row tail ih =>
      obtain ⟨i,e⟩ := row
      obtain ⟨pc, grant, obs, p⟩ := p
      have hi := indices (i,e) (by simp)
      let u := scalar b s i
      have keep : Image b u.mem := scalarImage s i hi image obs (writes i e (by simp))
      have running : u.status = .Running := (scalarLive s i hi).trans live
      obtain ⟨segment, loaded, finalLive, frame⟩ :=
        ih p (fun _ h => indices _ (by simp [h])) keep running (fun i e h => writes i e (by simp [h]))
      let fi : Fin words.length := ⟨i, hi.1⟩
      have observation : observe instructions[fi.val] s = e := by
        rw [List.getElem?_eq_getElem (show i < instructions.length from hi.1)] at obs
        exact Option.some.inj obs
      exact ⟨advance fi pc (away i hi.1) live image (evalScalar b s fi pc grant hi.2) observation segment,
        loaded, finalLive, (scalarFrame s i hi).trans frame⟩

end Quic.CertMessage.ARM64
