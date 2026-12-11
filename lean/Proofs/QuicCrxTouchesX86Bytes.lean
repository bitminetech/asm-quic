import Proofs.QuicCrxTouchesX86Run
import Std.Tactic.BVDecide

namespace Quic.CrxTouches.X86_64
open X86

private theorem readNBit (m : Mem) (a : Val) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) (word : 8 * byte + i < 64) :
    (m.readN a n).getLsbD (8 * byte + i) =
      (m.read (a + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing a byte with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases byte with
    | zero => simp [bit, show i < 64 by omega]
    | succ byte =>
      have ge : ¬8 * (byte + 1) + i < 8 := by omega
      have sub : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
      simp only [word, decide_true, ge, decide_false, Bool.not_false, Bool.true_and, sub,
        BitVec.getLsbD_of_ge (m.read a) _ (by omega : 8 ≤ 8 * (byte + 1) + i), Bool.or_false]
      rw [ih _ _ (by omega) (by omega), BitVec.add_assoc, show (1 : Val) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem wordRead (m : Mem) (p : Val) : m.readSize .q p = Registered.read64 m.read p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 8 * (i / 8) + i % 8 = i := by omega
  have b : i / 8 < 8 := by omega
  change (m.readN p 8).getLsbD i = _
  rw [← h, readNBit _ _ _ _ _ b (by omega) (by omega), h]
  unfold Registered.read64
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons, List.foldl_nil]
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  have bands : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨
      (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega
  rcases bands with small | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ |
      ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | lo <;>
    (simp (disch := omega) only [decide_eq_true, decide_eq_false, BitVec.getLsbD_of_ge,
      Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]
     congr 1
     all_goals first | omega | (rw [show i/8 = 0 by omega]; simp) | (congr 3; omega))

theorem writeN_other (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i, i < n → q ≠ p + BitVec.ofNat 64 i) :
    (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih _ _ _ ?_, Mem.read_write_ne _ _ _ _ (by simpa using apart 0 (by omega))]
    intro i hi
    have equality : p + 1 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i+1) := by
      rw [BitVec.ofNat_add]
      change p + 1 + BitVec.ofNat 64 i = p + (BitVec.ofNat 64 i + 1)
      bv_omega
    rw [equality]
    exact apart (i+1) (by omega)

private theorem write64_same (m : Mem) (p v : Val) (k : Nat) (lt : k < 8) :
    (m.writeSize .q p v).read (p + BitVec.ofNat 64 k) = v.extractLsb' (8*k) 8 := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with h | h | h | h | h | h | h | h <;> subst k
  all_goals
    simp only [Mem.writeSize, Size.bytes, Mem.writeN, BitVec.add_assoc, BitVec.add_zero,
      BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    simp (disch := bv_omega) only [Mem.read_write_same, Mem.read_write_ne]
    first | rfl | simp only [← BitVec.shiftRight_add, Nat.reduceAdd, BitVec.setWidth_ushiftRight_eq_extractLsb]

theorem wordWrite (m : Mem) (p v : Val) :
    (m.writeSize .q p v).read = Registered.write64 m.read p v := by
  funext q
  unfold Registered.write64
  by_cases inside : (q-p).toNat < 8
  · rw [if_pos inside]
    let i := (q-p).toNat
    have addr : q = p + BitVec.ofNat 64 i := by
      unfold i
      rw [BitVec.ofNat_toNat]
      bv_omega
    change _ = (v >>> (8*i)).truncate 8
    rw [addr, write64_same _ _ _ i inside]
    rfl
  · rw [if_neg inside]
    apply writeN_other
    intro i hi eq
    change i < 8 at hi
    apply inside
    have h : q-p = BitVec.ofNat 64 i := by rw [eq]; bv_omega
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi

private theorem getPair (m : Mem) (p : Val) (n i : Nat)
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

theorem layout (s : Cpu) :
    params s = Registered.interval s.mem.read s.regs.rsi ∧
    activePairs s = Registered.received s.mem.read s.regs.rdi := by
  constructor
  · simp only [params, pairAt, Registered.interval, wordRead]
  · unfold activePairs Registered.received
    simp only [← wordRead, countAtEntry]
    apply List.ext_getElem
    · simp [pairsFrom_length]
    · intro i hi hj
      rw [getPair s.mem (s.regs.rdi + 8) _ i hi, List.getElem_map, List.getElem_range]
      have offset : s.regs.rdi + 8 + BitVec.ofNat 64 (16*i) =
          s.regs.rdi + BitVec.ofNat 64 (8 + 16*i) := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        rfl
      rw [offset]
      simp only [pairAt, Registered.interval, wordRead]

theorem imageFrame (base out v : Val) (m : Mem) (loaded : HasImage base m)
    (apart : ∀ i, i < image.length → ∀ j, j < 8 → addr base i ≠ out + BitVec.ofNat 64 j) :
    HasImage base (m.writeSize .q out v) := by
  intro i hi
  unfold Mem.writeSize
  rw [writeN_other, loaded i hi]
  exact apart i hi

theorem stackFrame (s : Cpu) (v : Val)
    (apart : ∀ i, i < 8 → ∀ j, j < 8 → s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j) :
    (s.mem.writeSize .q s.regs.rdx v).readSize .q s.regs.rsp = retAddr s := by
  unfold retAddr Mem.readSize Mem.writeSize
  apply Mem.readN_congr
  intro i hi
  apply writeN_other
  exact apart i hi

theorem fetchedByteExecution (base : Val) (s : Cpu)
    (atPC : s.rip = base) (live : s.ms = none) (loaded : HasImage base s.mem)
    (limit : countAtEntry s ≤ 4) (canonLoop : canonical (addr base 16) = true)
    (canonExit : canonical (addr base 42) = true) (canonReturn : canonical (retAddr s) = true)
    (code : ∀ i, i < image.length → ∀ j, j < 8 → addr base i ≠ s.regs.rdx + BitVec.ofNat 64 j)
    (stack : ∀ i, i < 8 → ∀ j, j < 8 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j) :
    let args : Registered.Inputs := ⟨s.regs.rdi, s.regs.rsi, s.regs.rdx⟩
    let events := headTrace base s.regs.rdi s.regs.rsi ++
      scanTrace base (s.regs.rdi+8) (scan (params s) (activePairs s)).1 ++ tailTrace base s.regs.rdx s.regs.rsp
    ∃ t, Traced base s events t ∧ t.ms = none ∧ t.rip = retAddr s ∧
      t.mem.read = Registered.resultBytes s.mem.read args ∧
      t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rbx = s.regs.rbx ∧
      t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
      events.length ≤ 9 * (countAtEntry s + 1) + 8 := by
  obtain ⟨t, steps, status, pc, memory, rax, rsp, rbx, rbp, r12, r13, r14, r15, bound⟩ :=
    fetchedExecution base s atPC live loaded limit canonLoop canonExit canonReturn
      (fun v => imageFrame base s.regs.rdx v s.mem loaded code) (fun v => stackFrame s v stack)
  refine ⟨t, steps, status, pc, ?_, rax, rsp, rbx, rbp, r12, r13, r14, r15, bound⟩
  rw [memory, wordWrite, (layout s).1, (layout s).2]
  rfl

end Quic.CrxTouches.X86_64
