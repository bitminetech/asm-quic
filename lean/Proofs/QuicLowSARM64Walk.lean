import Proofs.QuicLowSARM64Steps
import Proofs.QuicLowSBaseline
import Proofs.QuicLowSReference

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.LowS.ARM64
open Arm64
open Quic.Baseline (Address)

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
    (apart : ∀ i, i < 8 → ∀ j, j < 252 → address base j ≠ address p i) :
    HasImage base (m.write64 p v) := by
  intro j
  obtain ⟨aligned, exec, word⟩ := img j
  let pc := site base j.val
  have distinct (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 8) :
      address pc k ≠ address p i := by
    have jBound : j.val < 63 := j.isLt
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

private theorem address_add (p : Address) (i j : Nat) :
    address (address p i) j = address p (i + j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem disjoint_bytes {a b : Address} {n m : Nat}
    (av : (region a n).Valid) (bv : (region b m).Valid)
    (disjoint : (region a n).Disjoint (region b m)) :
    ∀ i < n, ∀ j < m, address a i ≠ address b j := by
  intro i hi j hj e
  have ha := address_inside a n i av hi
  have hb := address_inside b m j bv hj
  rw [e] at ha
  exact disjoint _ ha hb

def event (p : Public) (i : Nat) : Access :=
  let pc := site p.entry i
  match i with
  | 0 => ⟨pc, some (p.buffer, 16), none⟩
  | 1 => ⟨pc, some (address p.buffer 16, 16), none⟩
  | 57 => ⟨pc, none, some (p.buffer, 16)⟩
  | 58 => ⟨pc, none, some (address p.buffer 16, 16)⟩
  | _ => ⟨pc, none, none⟩

def Plan (p : Public) : List Nat → State → State → Prop
  | [], s, t => s = t
  | i :: rest, s, t =>
    i < words.length ∧ s.pc = site p.entry i ∧ allowed s i ∧
    ((i = 0 ∨ i = 1 ∨ i = 57 ∨ i = 58) → r64 s .x0 = p.buffer) ∧
    Plan p rest (scalar p.entry s i) t

def along (base : Address) (s : State) (indices : List Nat) : State :=
  indices.foldl (scalar base) s

theorem scalarFrame (base : Address) (s : State) (i : Nat) (hi : i < 63) :
    Frame s (scalar base s i) := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (dsimp only [scalar]; try split)
  all_goals first
    | exact ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, rfl⟩
    | refine ⟨?_, rfl⟩
      intro j h0 h2 h3 h4 h5 h6 h7 h8 h9
      simp [State.setPC, State.setPState, State.writeReg64, RegFile.read, RegFile.write, h0, h2, h3, h4, h5, h6, h7, h8, h9]

theorem scalarLive (base : Address) (s : State) (i : Nat) (hi : i < 63) :
    (scalar base s i).status = s.status := by
  have h := congrArg State.status (scalarFrame base s i hi).2
  exact h

theorem scalarMemory (base : Address) (s : State) (i : Nat) (hi : i < 63) :
    (scalar base s i).mem =
      match i with
      | 57 => ((s.mem.write64 (r64 s .x0) (r64 s .x2)).write64 (r64 s .x0 + 8#64) (r64 s .x3))
      | 58 => ((s.mem.write64 (r64 s .x0 + 16#64) (r64 s .x4)).write64 (r64 s .x0 + 24#64) (r64 s .x5))
      | _ => s.mem := by
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [scalar, State.setPC, State.writeReg64, State.setPState, State.setMem]

theorem scalarObservation (p : Public) (s : State) (i : Fin words.length)
    (pc : s.pc = site p.entry i.val)
    (ptr : (i.val = 0 ∨ i.val = 1 ∨ i.val = 57 ∨ i.val = 58) → r64 s .x0 = p.buffer) :
    observe (instructions[i.val]'(by exact i.isLt)) s = event p i.val := by
  obtain ⟨i, hi⟩ := i
  change i < 63 at hi
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try
    simp only [Fin.val_mk, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
      observe, pc, event]
  all_goals
    dsimp only [Fin.val_mk] at ptr
    have h := ptr (by decide)
    simp [evalAddrMode, address, show s.readReg64 .x0 = p.buffer from h]

theorem frameRefl (s : State) : Frame s s :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => rfl, rfl⟩

theorem frameTrans {s t u : State} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  refine ⟨fun i h0 h2 h3 h4 h5 h6 h7 h8 h9 =>
    (tu.1 i h0 h2 h3 h4 h5 h6 h7 h8 h9).trans (st.1 i h0 h2 h3 h4 h5 h6 h7 h8 h9), ?_⟩
  have frozen := congrArg (fun v : State =>
    { v with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem }) tu.2
  exact frozen.trans st.2

def MemFrame (p : Public) (m n : Memory) : Prop :=
  HasImage p.entry n ∧
  (∀ a, ¬ (region p.buffer 32).Contains a → n.read8 a = m.read8 a) ∧
  (∀ a, n.perm a = m.perm a)

theorem MemFrame.refl {p : Public} {m : Memory} (loaded : HasImage p.entry m) :
    MemFrame p m m := ⟨loaded, fun _ _ => rfl, fun _ => rfl⟩

theorem MemFrame.trans {p : Public} {m n k : Memory} (mn : MemFrame p m n)
    (nk : MemFrame p n k) : MemFrame p m k :=
  ⟨nk.1, fun a h => (nk.2.1 a h).trans (mn.2.1 a h), fun a => (nk.2.2 a).trans (mn.2.2 a)⟩

theorem storeFrame {os : OS} (p : Public) (g : EntryGeometry os.profile p)
    (m : Memory) (v : Word) (offset : Nat) (bound : offset + 8 ≤ 32)
    (loaded : HasImage p.entry m) : MemFrame p m (m.write64 (address p.buffer offset) v) := by
  have gj : (region p.entry 252).Valid := by cases os <;> exact g.codeValid
  have dis : (region p.buffer 32).Disjoint (region p.entry 252) := by
    cases os <;> exact g.separateCode
  have separate := disjoint_bytes g.stateValid gj dis
  refine ⟨preserveImage p.entry _ m v loaded ?_, ?_, fun a => permWrite _ _ _ _⟩
  · intro i hi j hj
    rw [address_add]
    exact (separate _ (by omega) j hj).symm
  · intro a outside
    unfold Memory.read8
    rw [storeOther]
    intro i hi eq
    rw [address_add] at eq
    have inside := address_inside p.buffer 32 (offset + i) g.stateValid (by omega)
    exact outside (eq.symm ▸ inside)

theorem planExec {os : OS} (p : Public) (g : EntryGeometry os.profile p)
    {indices : List Nat} {s t : State} (plan : Plan p indices s t)
    (loaded : HasImage p.entry s.mem) (live : s.status = .Running) :
    Executes p.entry (indices.map (event p)) s t ∧ Frame s t ∧ MemFrame p s.mem t.mem := by
  induction indices generalizing s with
  | nil =>
    change s = t at plan
    subst t
    exact ⟨.stop _, frameRefl _, MemFrame.refl loaded⟩
  | cons i xs ih =>
    obtain ⟨valid, pc, grant, ptr, tail⟩ := plan
    let idx : Fin words.length := ⟨i, valid⟩
    have stepped := stepAt p.entry s (scalar p.entry s i) idx loaded live pc
      (evalScalar p.entry s idx pc grant) (scalarObservation p s idx pc ptr)
    have stepFrame : MemFrame p s.mem (scalar p.entry s i).mem := by
      by_cases first : i = 57
      · subst i
        have mem := scalarMemory p.entry s 57 (by decide)
        change (scalar p.entry s 57).mem =
          (s.mem.write64 (r64 s .x0) (r64 s .x2)).write64 (r64 s .x0 + 8#64) (r64 s .x3) at mem
        rw [mem, ptr (by decide)]
        have word0 := storeFrame (os := os) p g s.mem (r64 s .x2) 0 (by decide) loaded
        have word8 := storeFrame (os := os) p g _ (r64 s .x3) 8 (by decide) word0.1
        simpa [address] using word0.trans word8
      · by_cases second : i = 58
        · subst i
          have mem := scalarMemory p.entry s 58 (by decide)
          change (scalar p.entry s 58).mem =
            (s.mem.write64 (r64 s .x0 + 16#64) (r64 s .x4)).write64
            (r64 s .x0 + 24#64) (r64 s .x5) at mem
          rw [mem, ptr (by decide)]
          have word16 := storeFrame (os := os) p g s.mem (r64 s .x4) 16 (by decide) loaded
          have word24 := storeFrame (os := os) p g _ (r64 s .x5) 24 (by decide) word16.1
          exact word16.trans word24
        · rw [scalarMemory p.entry s i valid]
          split <;> first | contradiction | exact MemFrame.refl loaded
    obtain ⟨run, frame, memory⟩ := ih tail stepFrame.1 ((scalarLive p.entry s i valid).trans live)
    exact ⟨join stepped run, frameTrans (scalarFrame _ _ _ valid) frame, stepFrame.trans memory⟩

theorem planSites {p : Public} {indices : List Nat} {s t : State}
    (plan : Plan p indices s t) : ∀ i ∈ indices, i < words.length := by
  induction indices generalizing s with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨bound, _, _, _, tail⟩ := plan
    intro j member
    rcases List.mem_cons.mp member with rfl | member
    · exact bound
    · exact ih tail j member

theorem eventPC (p : Public) (i : Nat) : (event p i).pc = site p.entry i := by
  unfold event
  split <;> rfl

theorem planFootprint {os : OS} (p : Public) (g : EntryGeometry os.profile p)
    {indices : List Nat} {s t : State} (plan : Plan p indices s t) :
    ∀ e ∈ indices.map (event p), (region p.entry (imageExtent os.profile)).Contains e.pc ∧
      AllowsRead os.profile p e.read ∧ AllowsWrite p e.write ∧
      e.pc ∈ (List.range words.length).map (site p.entry) := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have bound : i < 63 := planSites plan i hi
  have size : imageExtent os.profile = 252 := by cases os <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eventPC, size]
    apply address_inside _ _ _ (by simpa only [size] using g.codeValid)
    omega
  · unfold event
    split
    next => exact Or.inl (by simpa [address] using access_inside p.buffer 32 0 16 g.stateValid (by decide) (by decide))
    next => exact Or.inl (access_inside p.buffer 32 16 16 g.stateValid (by decide) (by decide))
    all_goals trivial
  · unfold event
    split
    next => trivial
    next => trivial
    next => simpa [AllowsWrite, address] using access_inside p.buffer 32 0 16 g.stateValid (by decide) (by decide)
    next => exact access_inside p.buffer 32 16 16 g.stateValid (by decide) (by decide)
    next => trivial
  · exact List.mem_map.mpr ⟨i, List.mem_range.mpr bound, (eventPC p i).symm⟩

private theorem observePC (i : Instr) (s : State) : (observe i s).pc = s.pc := by
  cases i <;> rfl

theorem uniqueReturn {base ret : Address} {s t u : State} {xs ys : List Access}
    (first : Executes base xs s t) (second : Executes base ys s u)
    (left : t.pc = ret) (right : u.pc = ret)
    (firstBefore : ∀ e ∈ xs, e.pc ≠ ret) (secondBefore : ∀ e ∈ ys, e.pc ≠ ret) :
    xs = ys ∧ t = u := by
  induction first generalizing ys u with
  | stop s =>
    cases second with
    | stop => exact ⟨rfl, rfl⟩
    | @next _ before after inst _ _ _ =>
      exact (secondBefore (observe inst s) (List.mem_cons_self ..) ((observePC _ _).trans left)).elim
  | @next _ before after inst live fetched tail ih =>
    cases second with
    | stop => exact (firstBefore (observe inst before) (List.mem_cons_self ..) ((observePC _ _).trans right)).elim
    | next live' fetched' tail' =>
      have same := Option.some.inj (fetched.symm.trans fetched')
      subst same
      obtain ⟨traces, states⟩ := ih tail' left right
        (fun e h => firstBefore e (List.mem_cons_of_mem _ h))
        (fun e h => secondBefore e (List.mem_cons_of_mem _ h))
      exact ⟨congrArg (_ :: ·) traces, states⟩

end Quic.LowS.ARM64
