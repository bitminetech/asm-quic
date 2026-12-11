import Expected.QuicCidPutARM64
import Proofs.QuicCidPutContract
import Proofs.QuicCopyARM64

namespace Quic.CidPut.ARM64

open Arm64 Contract Quic.Baseline
open Quic.Copy (address Inside)
open Quic.Put24.Contract (Load)

theorem decodeImage : words.map decode = instructions.map some := by decide +kernel

theorem fetchImage (base : BitVec 64) (memory : Memory) (loaded : HasImage base memory)
    (i : Fin words.length) : (program base).fetchMem memory (site base i.val) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decodeImage
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 52 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let pc :=  base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : pc + BitVec.ofNat 64 j ≠ pointer := by
    unfold pc
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 13 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (pc + BitVec.ofNat 64 j) =
        m.cells (pc + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells pc = m.cells pc := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change pc.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec pc 4 = true ∧
    (m.write8 pointer byte).read32 pc = words[i.val]
  have sameExec : (m.write8 pointer byte).canExec pc 4 = m.canExec pc 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have sameWord : (m.write8 pointer byte).read32 pc = m.read32 pc := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

/-- An eight-byte store preserves every instruction word when its
destination is separated from all 52 code bytes. -/
theorem preserveImage64 {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 52 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (value : BitVec 64) : HasImage base (m.write64 pointer value) := by
  simp only [Memory.write64, BitVec.add_zero]
  refine preserveImage ?_ (by simpa using apart 7 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 6 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 5 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 4 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 3 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 2 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 1 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 0 (by decide)) _
  exact loaded


theorem stepAt (base : BitVec 64) (s t u : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i.val)
    (exec : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t)
    (events : List Access) (event : Access)
    (obs : observation (instructions[i.val]'(by exact i.isLt)) s = event)
    (tail : Executes base events t u) : Executes base (event :: events) s u := by
  rw [← obs]
  have fetched := fetchImage base s.mem loaded i
  rw [← pc] at fetched
  apply Executes.next running fetched
  rwa [exec]

theorem pcAdvance (base : BitVec 64) (i : Nat) :
    site base i + 4#64 = site base (i+1) := by
  unfold site address
  rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem followedBy (a : Executes base first s t) (b : Executes base rest t u) :
    Executes base (first ++ rest) s u := by
  induction a with
  | stop => exact b
  | next live fetch tail ih => exact .next live fetch (ih b)

theorem unchangedPerm (m : Memory) (p : BitVec 64) (f : BitVec 8) (q : BitVec 64) :
    (m.write8 p f).perm q = m.perm q := by
  by_cases h : q = p
  · subst q
    cases h : m.cells p with
    | none => simp [Memory.write8, Memory.perm, Memory.rawPerm, h]
    | some v =>
      obtain ⟨perm, byte⟩ := v
      cases perm <;> simp [Memory.write8, Memory.perm, Memory.rawPerm, Perm.rwx, h]
  · simp [Memory.write8, Memory.perm, h]


theorem unchangedPerm64 (m : Memory) (p value q : BitVec 64) :
    (m.write64 p value).perm q = m.perm q := by
  simp [Memory.write64, unchangedPerm]

theorem allPermCongr {a b : Memory} (same : ∀ q, a.perm q = b.perm q)
    (test : Option Perm → Bool) (p : BitVec 64) (n : Nat) :
    a.allPerm test p n = b.allPerm test p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, same, ih]

theorem readDifferent (m : Memory) (p q : BitVec 64) (b : BitVec 8) (h : q ≠ p) :
    (m.write8 p b).read8 q = m.read8 q := by
  simp [Memory.read8, Memory.write8, h]

theorem readSame (m : Memory) (p : BitVec 64) (b : BitVec 8) :
    (m.write8 p b).read8 p = b := by
  simp [Memory.read8, Memory.write8]

theorem wordRead (m : Memory) (p v : BitVec 64) (i : Nat) (bound : i < 8) :
    (m.write64 p v).read8 (address p i) = (v >>> (8*i)).setWidth 8 := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.write64, address, readSame, readDifferent, ← BitVec.setWidth_ushiftRight_eq_extractLsb]

theorem wordFrame (m : Memory) (p q v : BitVec 64)
    (apart : ∀ i, i < 8 → q ≠ address p i) :
    (m.write64 p v).read8 q = m.read8 q := by
  have disjoint (i : Fin 8) : q ≠ p + BitVec.ofNat 64 i.val := apart i.val i.isLt
  have p0 : q ≠ p := by simpa using (show q ≠ p + 0#64 from disjoint 0)
  have p1 : q ≠ p + 1#64 := disjoint 1
  have p2 : q ≠ p + 2#64 := disjoint 2
  have p3 : q ≠ p + 3#64 := disjoint 3
  have p4 : q ≠ p + 4#64 := disjoint 4
  have p5 : q ≠ p + 5#64 := disjoint 5
  have p6 : q ≠ p + 6#64 := disjoint 6
  have p7 : q ≠ p + 7#64 := disjoint 7
  simp [Memory.write64, readDifferent, p0, p1, p2, p3, p4, p5, p6, p7]

end Quic.CidPut.ARM64
