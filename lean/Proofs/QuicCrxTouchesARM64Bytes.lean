import Proofs.QuicCrxTouchesARM64Run
import Std.Tactic.BVDecide

namespace Quic.CrxTouches.ARM64
open Arm64

private theorem offsetAdd (p : Word) (i j : Nat) :
    p + BitVec.ofNat 64 i + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (i + j) := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

theorem wordRead (m : Memory) (p : Word) : m.read64 p = Registered.read64 m.read8 p := by
  unfold Memory.read64 Registered.read64
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  change i < 64 at hi
  simp only [Nat.sub_sub, show 8+8=16 by decide, show 8+16=24 by decide,
    show 8+24=32 by decide, show 8+32=40 by decide, show 8+40=48 by decide,
    show 8+48=56 by decide]
  have bands : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨
      (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega
  rcases bands with h | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ |
      ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | lo <;>
    simp (disch := omega) only [if_pos, if_neg, decide_eq_true, decide_eq_false,
      BitVec.getLsbD_of_ge, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
      Bool.not_true, Bool.not_false]

private theorem writeCellFrame (m : Memory) (p q value : Word)
    (away : ∀ i, i < 8 → q ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p value).cells q = m.cells q := by
  have zero : q ≠ p := by simpa using away 0 (by decide)
  simp [Memory.write64, Memory.write8, zero, away 1 (by decide), away 2 (by decide),
    away 3 (by decide), away 4 (by decide), away 5 (by decide), away 6 (by decide), away 7 (by decide)]

private theorem allPermAt (m : Memory) (f : Option Perm → Bool) (p : Word) (n i : Nat)
    (h : m.allPerm f p n = true) (hi : i < n) :
    f (m.perm (p + BitVec.ofNat 64 i)) = true := by
  induction n generalizing p i with
  | zero => omega
  | succ n ih =>
    have both : f (m.perm p) = true ∧ m.allPerm f (p + 1) n = true := by
      simpa [Memory.allPerm] using h
    obtain ⟨atHead, tail⟩ := both
    cases i with
    | zero => simpa using atHead
    | succ i =>
      have good := ih (p+1#64) i tail (by omega)
      rw [offsetAdd p 1 i, Nat.add_comm] at good
      exact good

theorem storePreservesImage (base output value : Word) (m : Memory)
    (loaded : HasImage base m) (allow : m.canWrite output 8 = true) :
    HasImage base (m.write64 output value) := by
  intro site
  obtain ⟨alignment, exec, word⟩ := loaded site
  let p := atSite base site.val
  have away (i : Nat) (hi : i < 4) (j : Nat) (hj : j < 8) :
      p + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j := by
    intro eq
    have canExec := allPermAt m (·.x) p 4 i exec hi
    have cannotExec := allPermAt m (fun perm => perm.w && !perm.x) output 8 j allow hj
    rw [← eq] at cannotExec
    change (m.perm (p + BitVec.ofNat 64 i)).x = true at canExec
    change ((m.perm (p + BitVec.ofNat 64 i)).w && !(m.perm (p + BitVec.ofNat 64 i)).x) = true at cannotExec
    rw [canExec] at cannotExec
    simp at cannotExec
  have cell (i : Nat) (hi : i < 4) :
      (m.write64 output value).cells (p + BitVec.ofNat 64 i) =
        m.cells (p + BitVec.ofNat 64 i) := writeCellFrame m output _ value (away i hi)
  have p0 : (m.write64 output value).cells p = m.cells p := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change p.toNat % 4 = 0 ∧ (m.write64 output value).canExec p 4 = true ∧
    (m.write64 output value).read32 p = words[site.val]
  have sameExec : (m.write64 output value).canExec p 4 = m.canExec p 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have sameWord : (m.write64 output value).read32 p = m.read32 p := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨alignment, sameExec.trans exec, sameWord.trans word⟩

theorem wordWrite (m : Memory) (p v : Word) :
    (m.write64 p v).read8 = Registered.write64 m.read8 p v := by
  funext q
  unfold Registered.write64
  by_cases inside : (q-p).toNat < 8
  · rw [if_pos inside]
    let i := (q-p).toNat
    have addr : q = p + BitVec.ofNat 64 i := by
      unfold i
      rw [BitVec.ofNat_toNat]
      bv_omega
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
      change i < 8 at inside
      omega
    change _ = (v >>> (8*i)).truncate 8
    rw [addr]
    rcases cases with h | h | h | h | h | h | h | h <;> rw [h] <;>
      simp [Memory.read8, Memory.write8, Memory.write64, BitVec.extractLsb'] <;> rfl
  · rw [if_neg inside]
    unfold Memory.read8
    rw [writeCellFrame]
    intro i hi eq
    apply inside
    have h : q-p = BitVec.ofNat 64 i := by rw [eq]; bv_omega
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi

private theorem getPair (m : Memory) (p : Word) (n i : Nat)
    (h : i < (pairsFrom m p n).length) :
    (pairsFrom m p n)[i] = pairAt m (p + BitVec.ofNat 64 (16*i)) := by
  induction n generalizing p i with
  | zero => simp [pairsFrom] at h
  | succ n ih =>
    cases i with
    | zero => simp [pairsFrom]
    | succ i =>
      have next : i < (pairsFrom m (p+16) n).length := by
        rw [pairsFrom_length] at h ⊢
        omega
      simp only [pairsFrom, List.getElem_cons_succ]
      rw [ih (p+16) i next]
      congr 1
      rw [show 16 * (i+1) = 16 + 16*i by omega, BitVec.ofNat_add, BitVec.add_assoc]
      rfl

theorem layout (s : State) :
    params s = Registered.interval s.mem.read8 (reg s 1) ∧
    activePairs s = Registered.received s.mem.read8 (reg s 0) := by
  constructor
  · simp only [params, pairAt, Registered.interval, wordRead]
  · unfold activePairs Registered.received
    simp only [← wordRead, countAtEntry]
    apply List.ext_getElem
    · simp [pairsFrom_length]
    · intro i hi hj
      rw [getPair s.mem (reg s 0 + 8) _ i hi, List.getElem_map, List.getElem_range]
      have offset : reg s 0 + 8 + BitVec.ofNat 64 (16*i) =
          reg s 0 + BitVec.ofNat 64 (8 + 16*i) := by
        rw [← offsetAdd (reg s 0) 8 (16*i)]
        rfl
      rw [offset]
      simp only [pairAt, Registered.interval, wordRead]

theorem fetchedByteExecution (base : Word) (s : State)
    (atPC : s.pc = base) (live : s.status = .Running) (image : HasImage base s.mem)
    (allowCount : s.mem.canRead (reg s 0) 8 = true)
    (allowStart : s.mem.canRead (reg s 1) 8 = true)
    (allowEnd : s.mem.canRead (reg s 1 + 8) 8 = true)
    (limit : countAtEntry s ≤ 4)
    (readable : readPairs s.mem (reg s 0 + 8) (countAtEntry s))
    (writeable : s.mem.canWrite (reg s 2) 8 = true) :
    let args : Registered.Inputs := ⟨reg s 0, reg s 1, reg s 2⟩
    let events := headTrace base (reg s 0) (reg s 1) ++
      scanTrace base (reg s 0 + 8) (scan (params s) (activePairs s)).1 ++ tailTrace base (reg s 2)
    ∃ t, Traced base s events t ∧ t.status = .Running ∧ t.pc = reg s 30 ∧
      t.mem.read8 = Registered.resultBytes s.mem.read8 args ∧
      t.sp = s.sp ∧ reg t 0 = 0 ∧ (∀ r, 8 ≤ r.toNat → reg t r = reg s r) ∧
      events.length ≤ 8 * (countAtEntry s + 1) + 6 := by
  obtain ⟨t,steps,live',pc,memory,sp,status,regs,bound⟩ := fetchedExecution base s atPC live image
    allowCount allowStart allowEnd limit readable writeable
    (fun value => storePreservesImage base (reg s 2) value s.mem image writeable)
  refine ⟨t,steps,live',pc,?_,sp,status,regs,bound⟩
  rw [memory, wordWrite, (layout s).1, (layout s).2]
  rfl

end Quic.CrxTouches.ARM64
