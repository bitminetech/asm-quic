import Proofs.QuicCvPutX86_64Scalar

namespace Quic.CvPut.X86_64

open X86 Quic.Baseline
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

abbrev Row := Nat × Access

def site (b : Val) (i : Nat) : Val := atOffset b offsets[i]!

def selected (i : Nat) : Instr := encodings[i]!.2

def bare (b : Val) (i : Nat) : Row :=
  (i, plain b offsets[i]! (selected i).len)
def reading (b : Val) (i : Nat) (a : Val) (n : Nat) : Row :=
  (i, readAt b offsets[i]! (selected i).len a n)
def writing (b : Val) (i : Nat) (a : Val) (n : Nat) : Row :=
  (i, writeAt b offsets[i]! (selected i).len a n)

def walk (base : Val) : List Row → Cpu → Cpu → Prop
  | [], s, t => s = t
  | (i, event) :: tail, s, t =>
    s.rip = site base i ∧ ReturnCanonical s i ∧ observe (selected i) s = event ∧
      walk base tail (scalar base s i) t

def along (base : Val) (s : Cpu) (rows : List Row) : Cpu :=
  rows.foldl (fun s row => scalar base s row.1) s

def Indices (rows : List Row) : Prop := ∀ row ∈ rows, InScalar row.1

def WritesAway (base : Val) (rows : List Row) : Prop :=
  ∀ i e, (i,e) ∈ rows → ∀ a width, e.write = some (a,width) →
    ∀ j < width, ∀ off < 178, atOffset a j ≠ atOffset base off

theorem writeOther (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i < n, q ≠ atOffset p i) : (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih]
    · apply Mem.read_write_ne
      simpa [atOffset] using apart 0 (by omega)
    · intro i hi
      rw [show atOffset (p + 1) i = atOffset p (i+1) by
        simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]]
      exact apart (i+1) (by omega)

theorem wordOther (m : Mem) (p q v : Val)
    (apart : ∀ i < 8, q ≠ atOffset p i) : (m.writeSize .q p v).read q = m.read q :=
  writeOther m p q v 8 apart

private theorem scalarLiveFrame (s : Cpu) (i : Nat) (h : InScalar i) :
    (scalar b s i).ms = s.ms ∧ CoreFrame s (scalar b s i) := by
  unfold InScalar at h
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [scalar, Regs.set, CoreFrame, withoutCaller, logic, Cpu.undefBit,
      Oracle.draw, Flags.add, Flags.sub, Flags.fromResult, Flags.logic]
  all_goals first | rfl | split <;> rfl

private theorem storeImage {s : State} (img : Image b s) (p v : Val) (sz : Size) (rip : Val)
    (away : ∀ j < sz.bytes, ∀ off < 178, atOffset p j ≠ atOffset b off) :
    Image b {s with cpu := {s.cpu with mem := s.cpu.mem.writeSize sz p v, rip := rip}} := by
  intro off h
  refine ⟨?_, (img off h).2⟩
  exact (writeOther _ _ _ _ _ (fun j hj => Ne.symm (away j hj off h))).trans (img off h).1

private theorem scalarImage {s : State} (i : Nat) (hi : InScalar i) (img : Image b s)
    (obs : observe (selected i) s.cpu = e)
    (away : ∀ a w, e.write = some (a,w) → ∀ j < w, ∀ off < 178, atOffset a j ≠ atOffset b off) :
    Image b {s with cpu := scalar b s.cpu i} := by
  unfold InScalar at hi
  have indices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals subst e
  · exact img
  · exact img
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · exact img
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · exact img
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · exact img
  · exact img
  · exact img
  · exact img
  · exact img
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · exact img
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · exact img
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · apply storeImage img
    exact away _ _ (by simp [selected, encodings, observe, Ea.addr, Ea.offset, atOffset, Regs.get, Size.bytes])
  · exact img
  · exact img
  · exact img
  · exact img
  · exact img

theorem segmentOfPlan (p : walk b rows s.cpu t) (indices : Indices rows)
    (away : ∀ off < 178, atOffset b off ≠ resume) (img : Image b s)
    (live : s.cpu.ms = none) (code : CanonicalCode b) (writes : WritesAway b rows) :
    Segment b resume s (rows.map Prod.snd) {s with cpu := t} ∧
      Image b {s with cpu := t} ∧ t.ms = none ∧ CoreFrame s.cpu t := by
  induction rows generalizing s with
  | nil =>
    have eq : s.cpu = t := p
    subst t
    exact ⟨.atEnd _, img, live, .refl _⟩
  | cons row tail ih =>
    obtain ⟨i,e⟩ := row
    obtain ⟨pc, ret, obs, rest⟩ := p
    have hi := indices (i,e) (by simp)
    let u : State := {s with cpu := scalar b s.cpu i}
    have keep : Image b u := scalarImage i hi img obs (writes i e (by simp))
    obtain ⟨keepsLive, core⟩ := scalarLiveFrame (b := b) s.cpu i hi
    have running : u.cpu.ms = none := keepsLive.trans live
    obtain ⟨segment, loaded, finalLive, frame⟩ :=
      ih (s := u) rest (fun _ h => indices _ (by simp [h])) keep running
        (fun i e h => writes i e (by simp [h]))
    let fi : Fin encodings.length := ⟨i, hi.1⟩
    have siteEq : site b i = atOffset b (offset fi) := by
      rw [site, offset, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show i < offsets.length from hi.1)]
      rfl
    have see : observe (inst fi) s.cpu = e := by
      rw [← obs, selected, inst, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem fi.isLt]
      rfl
    have offLt : offset fi < 178 :=
      (by decide +kernel : ∀ j : Fin encodings.length, offset j < 178) fi
    have here := pc.trans siteEq
    exact ⟨advance fi img here (away _ offLt) live
      (scalarDecoded b s.cpu fi hi here live code ret) see segment,
      loaded, finalLive, core.trans frame⟩

end Quic.CvPut.X86_64
