import Proofs.QuicDerTakeARM64Steps
import Proofs.QuicDerTakeBaseline
import Proofs.QuicDerTakeReference

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerTake.ARM64
open Arm64
open Quic.Baseline (Address)

private abbrev Word := BitVec 64

theorem storeOther (m : Memory) (p a : Address) (v : Word)
    (apart : ∀ i, i < 8 → a ≠ address p i) : (m.write64 p v).cells a = m.cells a := by
  have a0 : a ≠ p + 0#64 := apart 0 (by decide)
  have a1 : a ≠ p + 1#64 := apart 1 (by decide)
  have a2 : a ≠ p + 2#64 := apart 2 (by decide)
  have a3 : a ≠ p + 3#64 := apart 3 (by decide)
  have a4 : a ≠ p + 4#64 := apart 4 (by decide)
  have a5 : a ≠ p + 5#64 := apart 5 (by decide)
  have a6 : a ≠ p + 6#64 := apart 6 (by decide)
  have a7 : a ≠ p + 7#64 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, if_neg a0, if_neg a1, if_neg a2,
    if_neg a3, if_neg a4, if_neg a5, if_neg a6, if_neg a7]

private theorem permWrite8 (m : Memory) (p a : Address) (v : BitVec 8) :
    (m.write8 p v).perm a = m.perm a := by
  by_cases h : a = p
  · subst a
    cases e : m.cells p with
    | none => simp [Memory.perm, Memory.write8, Memory.rawPerm, e]
    | some cell =>
      obtain ⟨perms, byte⟩ := cell
      cases perms <;> simp [Memory.perm, Memory.write8, Memory.rawPerm, e, Perm.rwx]
  · simp [Memory.perm, Memory.write8, h]

theorem permWrite (m : Memory) (p a : Address) (v : Word) :
    (m.write64 p v).perm a = m.perm a := by simp only [Memory.write64, permWrite8]

private theorem preserveImage (base p : Address) (m : Memory) (v : Word)
    (img : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 180 → address base j ≠ address p i) :
    HasImage base (m.write64 p v) := by
  intro j
  obtain ⟨aligned, exec, word⟩ := img j
  let pc := site base j.val
  have distinct (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 8) :
      address pc k ≠ address p i := by
    have jBound : j.val < 45 := j.isLt
    have addr : address pc k = address base (4*j.val+k) := by
      simp [pc, site, address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [addr]
    exact apart i hi _ (by omega)
  have cell (k : Nat) (hk : k < 4) :
      (m.write64 p v).cells (address pc k) = m.cells (address pc k) :=
    storeOther m p _ v fun i hi => distinct k hk i hi
  have read (k : Nat) (hk : k < 4) :
      (m.write64 p v).read8 (address pc k) = m.read8 (address pc k) := by
    unfold Memory.read8
    rw [cell k hk]
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [Memory.canExec, Memory.allPerm, permWrite] using exec
  · rw [← word]
    change (m.write64 p v).read32 pc = m.read32 pc
    unfold Memory.read32
    have r0 : (m.write64 p v).read8 (pc + 0#64) = m.read8 (pc + 0#64) := read 0 (by decide)
    have r1 : (m.write64 p v).read8 (pc + 1#64) = m.read8 (pc + 1#64) := read 1 (by decide)
    have r2 : (m.write64 p v).read8 (pc + 2#64) = m.read8 (pc + 2#64) := read 2 (by decide)
    have r3 : (m.write64 p v).read8 (pc + 3#64) = m.read8 (pc + 3#64) := read 3 (by decide)
    simp only [r0, r1, r2, r3]

private def offsets : List Nat := (List.range 45).map (Nat.mul 4)

theorem traceSafe (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (e : Access) (he : e ∈ trace p) :
    (region p.entry (imageExtent os.profile)).Contains e.pc ∧
      AllowsRead os.profile p e.read ∧ AllowsWrite p e.write ∧
      e.pc ∈ ordinary p.entry := by
  obtain ⟨loc, hloc, rfl⟩ := List.mem_map.mp he
  have approved (r : Route) : ∀ loc ∈ traceSites r, ApprovedSite os.profile offsets r loc := by
    have check : (traceSites r).all (fun i => decide (ApprovedSite os.profile offsets r i)) = true := by
      cases os <;> cases r
      all_goals try (rename_i b; cases b)
      all_goals decide +kernel
    intro i hi
    exact of_decide_eq_true (List.all_eq_true.mp check i hi)
  simpa [ordinary, offsets, List.map_map, Function.comp_def, site] using
    approved_observation p g loc (approved _ loc hloc)

def sitesValid (sites : List (Nat × Location)) : Prop :=
  ∀ loc ∈ sites, loc.1 % 4 = 0 ∧ loc.1 < 180

theorem routeSitesValid (r : Route) : sitesValid (traceSites r) := by
  have check : (traceSites r).all (fun loc => decide (loc.1 % 4 = 0 ∧ loc.1 < 180)) = true := by
    cases r
    all_goals try (rename_i b; cases b)
    all_goals decide +kernel
  exact fun row h => of_decide_eq_true (List.all_eq_true.mp check row h)

def Plan (base : Address) (p : Public) : List (Nat × Location) → State → State → Prop
  | [], s, t => s = t
  | loc :: rest, s, t =>
    let i := loc.1 / 4
    s.pc = site base i ∧ allowed s i ∧
    (instructions[i]?.map fun inst => observe inst s) = some (observedAt p loc) ∧
    (38 ≤ i ∧ i ≤ 40 → r64 s .x2 = p.output) ∧
    Plan base p rest (scalar base s i) t

theorem scalarFrame (base : Address) (s : State) (i : Nat) (hi : i < 45) :
    Frame s (scalar base s i) := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (dsimp only [scalar]; try split)
  all_goals first
    | exact ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, rfl⟩
    | refine ⟨?_, rfl⟩
      intro j h0 h2 h3 h4 h5 h6 h7 h8 h9
      simp [State.setPC, State.writeReg64, RegFile.read, RegFile.write, h0, h2, h3, h4, h5, h6, h7, h8, h9]

theorem scalarLive (base : Address) (s : State) (i : Nat) (hi : i < 45) :
    (scalar base s i).status = s.status := by
  have eq := congrArg State.status (scalarFrame base s i hi).2
  exact eq

private theorem scalarImage (profile) (base : Address) (p : Public) (g : EntryGeometry profile p)
    (entry : base = p.entry) (extent : imageExtent profile = 180)
    (s : State) (i : Nat) (hi : i < 45) (out : 38 ≤ i ∧ i ≤ 40 → r64 s .x2 = p.output)
    (img : HasImage base s.mem) : HasImage base (scalar base s i).mem := by
  have stores (which : 38 ≤ i ∧ i ≤ 40) (off : Nat) (bound : off + 8 ≤ 24) (v : Word) :
      HasImage base (s.mem.write64 (use .x2 off s) v) := by
    apply preserveImage _ _ _ _ img
    intro a ha j hj same
    have aIn : (region p.output 24).Contains (address p.output (off + a)) :=
      address_inside _ _ _ g.outputValid (by omega)
    have jIn : (region p.entry (imageExtent profile)).Contains (address base j) := by
      rw [entry]
      exact address_inside _ _ _ g.codeValid (by omega)
    apply g.separatedImage (address p.output (off + a)) aIn
    have col : address (use .x2 off s) a = address p.output (off + a) := by
      unfold use r64
      rw [show s.readReg64 .x2 = p.output from out which]
      simp [address, BitVec.ofNat_add, BitVec.add_assoc]
    rw [← col, ← same]
    exact jIn
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (dsimp only [scalar]; try split)
  all_goals first | exact img | apply stores <;> decide

theorem planExec (profile) (base : Address) (p : Public) (g : EntryGeometry profile p)
    (entry : base = p.entry) (extent : imageExtent profile = 180)
    (rows : List (Nat × Location)) (valid : sitesValid rows) (s t : State)
    (plan : Plan base p rows s t) (live : s.status = .Running)
    (img : HasImage base s.mem) :
    Executes base (rows.map (observedAt p)) s t := by
  induction rows generalizing s with
  | nil =>
    have eq : s = t := plan
    subst t
    exact .stop _
  | cons row rest ih =>
    obtain ⟨pc, allow, obs, out, tail⟩ := plan
    have bound : row.1 / 4 < 45 := by
      have h := (valid row List.mem_cons_self).2
      omega
    let i : Fin words.length := ⟨row.1 / 4, bound⟩
    have next := evalScalar base s i pc allow
    have fetched := fetchImage base s.mem img i
    rw [← pc] at fetched
    simp only [List.getElem?_eq_getElem (show row.1 / 4 < instructions.length from bound),
      Option.map_some, Option.some.injEq] at obs
    simp only [List.map_cons]
    rw [← obs]
    refine .next live fetched ?_
    change Executes base (rest.map (observedAt p)) (one base i s) t
    rw [next]
    apply ih (fun row h => valid row (List.mem_cons_of_mem _ h)) _ tail
    · rw [scalarLive _ _ _ bound, live]
    · exact scalarImage profile base p g entry extent s _ bound out img


theorem frameTrans {s t u : State} (a : Frame s t) (b : Frame t u) : Frame s u := by
  refine ⟨fun i a0 a2 a3 a4 a5 a6 a7 a8 a9 => (b.1 i a0 a2 a3 a4 a5 a6 a7 a8 a9).trans (a.1 i a0 a2 a3 a4 a5 a6 a7 a8 a9), ?_⟩
  have h := congrArg (fun t : State =>
      {t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem}) b.2
  exact h.trans a.2

theorem planFrame (base : Address) (p : Public) (rows : List (Nat × Location)) (s t : State)
    (valid : sitesValid rows) (plan : Plan base p rows s t) : Frame s t := by
  induction rows generalizing s with
  | nil =>
    have eq : s = t := plan
    subst t
    exact ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, rfl⟩
  | cons row rest ih =>
    obtain ⟨_, _, _, _, tail⟩ := plan
    have bound : row.1 / 4 < 45 := by
      have h := (valid row List.mem_cons_self).2
      omega
    exact frameTrans (scalarFrame base s _ bound)
      (ih _ (fun r hr => valid r (List.mem_cons_of_mem _ hr)) tail)

end Quic.DerTake.ARM64
