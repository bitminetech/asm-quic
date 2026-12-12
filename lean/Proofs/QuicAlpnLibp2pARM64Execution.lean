import Proofs.QuicAlpnLibp2pARM64Safety

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Quic.AlpnLibp2p.ARM64

open Arm64
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load)

theorem scalarFrame (base : Address) (s : State) (i : Nat) (hi : i < 50) :
    Frame s (scalar base s i) := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (dsimp only [scalar]; try split)
  all_goals first
    | exact ⟨fun _ _ _ _ _ _ => rfl, rfl⟩
    | refine ⟨?_, rfl⟩
      intro j h0 h3 h4 h5 h7
      simp [State.setPC, State.writeReg64, State.setPState, RegFile.read, RegFile.write, h0, h3, h4, h5, h7, r7]

theorem scalarLive (base : Address) (s : State) (i : Nat) (hi : i < 50) :
    (scalar base s i).status = s.status := by
  have eq := congrArg State.status (scalarFrame base s i hi).2
  exact eq

theorem storeOther (m : Memory) (p a : Address) (v : BitVec 64)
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

theorem permWrite (m : Memory) (p a : Address) (v : BitVec 64) :
    (m.write64 p v).perm a = m.perm a := by simp only [Memory.write64, permWrite8]

theorem preserveImage (base p : Address) (m : Memory) (v : BitVec 64)
    (img : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 200 → address base j ≠ address p i) :
    HasImage base (m.write64 p v) := by
  intro j
  obtain ⟨aligned, exec, word⟩ := img j
  let pc := site base j.val
  have distinct (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 8) :
      address pc k ≠ address p i := by
    have jBound : j.val < 50 := j.isLt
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

theorem frameTrans {s t u : State} (a : Frame s t) (b : Frame t u) : Frame s u := by
  refine ⟨fun i a0 a3 a4 a5 a7 => (b.1 i a0 a3 a4 a5 a7).trans (a.1 i a0 a3 a4 a5 a7), ?_⟩
  have h := congrArg (fun t : State =>
      {t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem}) b.2
  exact h.trans a.2

theorem planFrame (base : Address) (rows : List Row) (s t : State)
    (valid : Indices rows) (run : plan base rows s t) : Frame s t := by
  induction rows generalizing s with
  | nil =>
    have eq : s = t := run
    subst t
    exact ⟨fun _ _ _ _ _ _ => rfl, rfl⟩
  | cons row rest ih =>
    rcases row with ⟨i, e⟩
    exact frameTrans (scalarFrame base s i (valid _ List.mem_cons_self))
      (ih _ (fun r hr => valid r (List.mem_cons_of_mem _ hr)) run.2.2.2)

private theorem scalarImage (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (s : State) (row : Row) (idx : row.1 < 50)
    (obs : (instructions[row.1]?.map (fun inst => observe inst s)) = some row.2)
    (safe : Safe os p row.2) (img : HasImage p.entry s.mem) :
    HasImage p.entry (scalar p.entry s row.1).mem := by
  rcases row with ⟨i, e⟩
  have hmem (j : Nat) (hj : j < 50) :
      (scalar p.entry s j).mem =
        if j = 47 then s.mem.write64 (s.readReg64 .x2) (s.readReg64 r7) else s.mem := by
    have alternatives : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨ j = 48 ∨ j = 49 := by omega
    rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp [scalar, State.setPC, State.setMem, State.writeReg64, State.setPState, use, r64, address]
    all_goals split <;> rfl
  change HasImage p.entry (scalar p.entry s i).mem
  rw [hmem _ idx]
  by_cases hstore : i = 47
  · subst i
    simp only [if_pos rfl]
    have hwr := safe.2.2.2.1
    have hw : e.write = some (s.readReg64 .x2, 8) := by
      simp [instructions, observe, evalAddrMode, address] at obs
      rw [← obs]
    rw [hw] at hwr
    change p.output.toNat ≤ (s.readReg64 .x2).toNat ∧
      (s.readReg64 .x2).toNat + 8 ≤ p.output.toNat + 8 at hwr
    have hOut : s.readReg64 .x2 = p.output := by
      apply BitVec.eq_of_toNat_eq
      omega
    rw [hOut]
    apply preserveImage _ _ _ _ img
    intro k hk j hj eq
    have hc : imageExtent os.profile = 200 := by cases os <;> rfl
    have valid := g.codeValid
    rw [hc] at valid
    have hmem := addressInside p.entry 200 j valid hj
    rw [← hc, eq] at hmem
    exact g.separatedImage _ (addressInside _ _ _ g.outputValid hk) hmem
  · simpa [hstore] using img

theorem executePlan (os : OS) (p : Public) (g : EntryGeometry os.profile p)
    (rows : List Row) (valid : Indices rows) (s t : State)
    (run : plan p.entry rows s t) (live : s.status = .Running) (img : HasImage p.entry s.mem)
    (safe : ∀ e ∈ rows.map Prod.snd, Safe os p e) : Executes p.entry (rows.map Prod.snd) s t := by
  induction rows generalizing s with
  | nil =>
    have h : s = t := run
    subst t
    exact .stop _
  | cons row tail ih =>
    obtain ⟨i, e⟩ := row
    obtain ⟨pc, grant, obs, more⟩ := run
    have bound : i < 50 := valid _ List.mem_cons_self
    let idx : Fin words.length := ⟨i, bound⟩
    have step := evalScalar p.entry s idx pc grant
    have fetch := fetchImage p.entry s.mem img idx
    rw [← pc] at fetch
    have observation := obs
    simp only [List.getElem?_eq_getElem (show i < instructions.length from bound),
      Option.map_some, Option.some.injEq] at observation
    simp only [List.map_cons, Prod.snd]
    rw [← observation]
    refine .next live fetch ?_
    change Executes p.entry (tail.map Prod.snd) (one p.entry idx s) t
    rw [step]
    apply ih (fun r hr => valid r (List.mem_cons_of_mem _ hr)) _ more
    · exact (scalarLive p.entry s i bound).trans live
    · exact scalarImage os p g s (i,e) bound obs (safe e List.mem_cons_self) img
    · exact fun ev hev => safe ev (List.mem_cons_of_mem _ hev)

end Quic.AlpnLibp2p.ARM64
