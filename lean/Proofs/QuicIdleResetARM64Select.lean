import Expected.QuicIdleResetARM64

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

def put (s : State) (r : BitVec 5) (v : Word) := s.writeReg64 (.gpr r) v
def cmp (a b : Word) := (AddWithCarry64 a (~~~b) true).2
private def atPC (base : Word) (n : Nat) (s : State) := s.setPC (addr base n)

theorem cmpCarry (a b : Word) : (cmp a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem cmpZero (a b : Word) : (cmp a b).z = decide (a.toNat = b.toNat) := by
  let sum : BitVec 65 := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    have maxA := a.isLt
    have maxB := b.isLt
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (sum.setWidth 64 == 0#64) = _
  have resultNat : (sum.setWidth 64).toNat = (2^64 - b.toNat + a.toNat) % 2^64 := by
    rw [BitVec.toNat_setWidth, sumNat]
  by_cases h : a.toNat = b.toNat
  · have he : sum.setWidth 64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have bounded := b.isLt
      rw [resultNat]
      change _ = 0
      omega
    simp [he, h]
  · have he : sum.setWidth 64 ≠ 0#64 := by
      intro hzero
      have result := congrArg BitVec.toNat hzero
      rw [resultNat] at result
      change _ = 0 at result
      have maxA := a.isLt
      have maxB := b.isLt
      omega
    simp [he, h]

private theorem condHI (a b : Word) : ConditionHolds .HI (cmp a b) =
    decide (b.toNat < a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ConditionHolds, cmpCarry, cmpZero, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem getPut (s : State) (a b : BitVec 5) (v : Word) (dst : a ≠ 31) :
    ptr (put s a v) b = if b = a then v else ptr s b := by
  change a ≠ 31#5 at dst
  by_cases src : b = 31#5
  · subst b
    have diff : 31#5 ≠ a := fun h => dst h.symm
    simp only [ptr, State.readReg64, RegFile.read, beq_iff_eq, if_true, if_neg diff]
  · simp only [ptr, put, State.readReg64, State.writeReg64, RegFile.write, RegFile.read,
      beq_iff_eq, if_neg src, if_neg dst]

@[simp] theorem getSetPC (s : State) (pc : Word) (r : BitVec 5) : ptr (s.setPC pc) r = ptr s r := rfl
@[simp] private theorem getSetPState (s : State) (ps : PState) (r : BitVec 5) :
    ptr (s.setPState ps) r = ptr s r := rfl

theorem getPutSelf (s : State) (a : BitVec 5) (v : Word) (dst : a ≠ 31) :
    ptr (put s a v) a = v := by rw [getPut s a a v dst, if_pos rfl]

theorem getPutNe (s : State) (a b : BitVec 5) (v : Word) (dst : a ≠ 31) (h : b ≠ a) :
    ptr (put s a v) b = ptr s b := by rw [getPut s a b v dst, if_neg h]

private theorem fetchStep (base : Word) (s u t : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base i.val) (instr : Instr) (decoded : decode words[i.val] = some instr)
    (ev : observe s instr = event) (exec : (program base).evalInst instr s = u)
    (rest : Fetched (program base) u trace t) (stable : frame u = frame s) :
    Fetched (program base) s (event :: trace) t := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have fetch : (program base).fetchMem s.mem s.pc = some instr := by
    rw [pc]
    simp only [program, Program.fetchMem, aligned, executable, word, decoded, Bool.not_true]
    rfl
  rw [← ev, ← exec] at *
  exact .next running fetch stable rest

theorem pureStep (base : Word) (i j : Nat) (s u t : State)
    (valid : i < words.length)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base i) (instr : Instr) (decoded : decode words[i] = some instr)
    (observation : observe s instr = plain base i)
    (exec : (program base).evalInst instr s = u.setPC (addr base j))
    (rest : Fetched (program base) (u.setPC (addr base j)) trace t)
    (stable : frame u = frame s := by rfl) :
    Fetched (program base) s (plain base i :: trace) t :=
  fetchStep base s (u.setPC (addr base j)) t ⟨i,valid⟩ image running pc instr decoded observation exec rest stable

private theorem pcAdvance (base : Word) (n : Nat) (s : State) (h : s.pc = addr base n) :
    s.advancePC = s.setPC (addr base (n+1)) := by
  simp [State.advancePC, State.setPC, addr, h, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem pcJump (base : Word) (i j : Nat) (s : State) (h : s.pc = addr base i)
    (d : Word) (hd : BitVec.ofNat 64 (4*i) + d = BitVec.ofNat 64 (4*j)) :
    s.setPC (s.pc + d) = s.setPC (addr base j) := by
  simp only [h, addr, BitVec.add_assoc, hd]

private theorem append {p : Program} {s u t : State} {a b : List Event}
    (first : Fetched p s a u) (last : Fetched p u b t) : Fetched p s (a ++ b) t := by
  induction first with
  | done => exact last
  | next live fetch stable _ ih => exact .next live fetch stable (ih last)

theorem moveWideStep (base : Word) (i : Nat) (s u : State) (op : MoveWideOp)
    (imm : BitVec 16) (shift : Nat) (dst : BitVec 5) (valid : i < words.length)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = addr base i)
    (decoded : decode words[i] = some (.moveWide .W64 op (.gpr dst) imm shift))
    (reg : u = put s dst
      (let v := imm.zeroExtend 64 <<< shift
       match op with
       | .MOVZ => v
       | .MOVN => ~~~v
       | .MOVK => (ptr s dst &&& ~~~(0xffff#64 <<< shift)) ||| v)) :
    Fetched (program base) s [plain base i] (u.setPC (addr base (i+1))) := by
  refine pureStep base i (i+1) s u _ valid image running pc _ decoded ?_ ?_ (.done _) ?_
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, plain, pc]
  · rw [reg]
    cases op <;> exact pcAdvance _ _ _ pc
  · rw [reg]
    rfl

theorem branchHi (base : Word) (i : Nat) (s : State) (a b : Word)
    (valid : i < words.length) (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base i) (ps : s.pstate = (cmp a b))
    (width : Word) (j : Nat) (hWidth : BitVec.ofNat 64 (4*i) + width = BitVec.ofNat 64 (4*j))
    (decoded : decode words[i] = some (.bCond .HI width)) :
    Fetched (program base) s [plain base i] (s.setPC (addr base (if b.toNat < a.toNat then j else i+1))) := by
  refine pureStep base i _ s s _ valid image running pc _ decoded ?_ ?_ (.done _)
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, plain, pc]
  · change (if ConditionHolds .HI s.pstate then s.setPC (s.pc + width) else s.advancePC) = _
    rw [ps, condHI]
    by_cases cond : b.toNat < a.toNat
    · simpa only [cond, decide_true, if_true] using pcJump base i j s pc width hWidth
    · simpa only [cond, decide_false, Bool.false_eq_true, if_false] using pcAdvance base i s pc

theorem cmpStep (base : Word) (i : Nat) (s : State) (a b : BitVec 5)
    (valid : i < words.length) (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base i)
    (decoded : decode words[i] = some (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0)) :
    Fetched (program base) s [plain base i]
      ((s.setPState (cmp (ptr s a) (ptr s b))).setPC (addr base (i+1))) := by
  refine pureStep base i (i+1) s (s.setPState _) _ valid image running pc _ decoded ?_ ?_ (.done _)
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, plain, pc]
  · have same : shift64 (ptr s b) .LSL 0 = ptr s b := by simp [shift64]
    change (s.setPState (cmp (ptr s a) (shift64 (ptr s b) .LSL 0))).advancePC = _
    rw [same]
    exact pcAdvance base i (s.setPState (cmp (ptr s a) (ptr s b))) pc

private theorem convert (base : Word) (s : State) (pc : s.pc = addr base 6)
    (live : s.status = .Running) (image : HasImage base s.mem) :
    ∃ t, Fetched (program base) s
        ((convertOffsets (maxMilliseconds < (ptr s 10).toNat)).map (plain base)) t ∧
      t.pc = addr base 16 ∧ t.status = .Running ∧
      ptr t 10 = saturatedMicros (ptr s 10) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ ∀ i, i ≠ 10 → i ≠ 11 → ptr t i = ptr s i := by
  let limit : Word := 0x4189374bc6a7ef
  let q7 := (put s 11 0xa7ef).setPC (addr base 7)
  let q8 := (put q7 11 0x4bc6a7ef).setPC (addr base 8)
  let q9 := (put q8 11 0x89374bc6a7ef).setPC (addr base 9)
  let q10 := (put q9 11 limit).setPC (addr base 10)
  have step6 : Fetched (program base) s [plain base 6] q7 :=
    moveWideStep base 6 s _ .MOVZ 0xa7ef 0 11 (by decide) image live pc (by decide +kernel) rfl
  have step7 : Fetched (program base) q7 [plain base 7] q8 := by
    apply moveWideStep base 7 q7 _ .MOVK 0x4bc6 16 11 (by decide) image live rfl (by decide +kernel)
    change put q7 11 _ = _
    simp only [q7, getSetPC, getPutSelf _ 11 _ (by decide)]
    rfl
  have step8 : Fetched (program base) q8 [plain base 8] q9 := by
    apply moveWideStep base 8 q8 _ .MOVK 0x8937 32 11 (by decide) image live rfl (by decide +kernel)
    change put q8 11 _ = _
    simp only [q8, getSetPC, getPutSelf _ 11 _ (by decide)]
    rfl
  have step9 : Fetched (program base) q9 [plain base 9] q10 := by
    apply moveWideStep base 9 q9 _ .MOVK 0x41 48 11 (by decide) image live rfl (by decide +kernel)
    change put q9 11 _ = _
    simp only [q9, getSetPC, getPutSelf _ 11 _ (by decide)]
    rfl
  let q11 := (q10.setPState (cmp (ptr q10 10) (ptr q10 11))).setPC (addr base 11)
  have step10 : Fetched (program base) q10 [plain base 10] q11 :=
    cmpStep base 10 q10 10 11 (by decide) image live rfl (by decide +kernel)
  have start : Fetched (program base) s ([6,7,8,9,10].map (plain base)) q11 :=
    append step6 (append step7 (append step8 (append step9 step10)))
  have q11a : ptr q10 10 = ptr s 10 := by
    simp only [q10, q9, q8, q7, getSetPC, getPutNe _ 11 10 _ (by decide) (by decide)]
  have q11b : ptr q10 11 = limit := by
    change ptr (put q9 11 limit) 11 = _
    rw [getPutSelf _ _ _ (by decide)]
  have hLimit : limit.toNat = maxMilliseconds := by decide
  have hinge := branchHi base 11 q11 (ptr q10 10) (ptr q10 11) (by decide)
    image live rfl rfl 16 15 (by decide) (by decide +kernel)
  rw [q11a, q11b, hLimit] at hinge
  by_cases hi : maxMilliseconds < (ptr s 10).toNat
  · simp only [if_pos hi] at hinge
    let q15 := q11.setPC (addr base 15)
    let t := (put q15 10 disabled).setPC (addr base 16)
    have step15 : Fetched (program base) q15 [plain base 15] t :=
      moveWideStep base 15 q15 _ .MOVN 0 0 10 (by decide) image live rfl (by decide +kernel) rfl
    refine ⟨t, ?_, rfl, live, ?_, rfl, rfl, ?_⟩
    · simpa only [convertOffsets, if_pos hi, List.map_append] using append start (append hinge step15)
    · change ptr (put q15 10 disabled) 10 = _
      rw [getPutSelf _ _ _ (by decide), saturatedMicros, if_pos hi]
    · intro i a b
      change ptr (put q15 10 disabled) i = _
      simp only [getPutNe _ 10 _ _ (by decide) a]
      change ptr (put q9 11 limit) i = _
      simp only [getPutNe _ 11 _ _ (by decide) b]
      change ptr (put q8 11 0x89374bc6a7ef) i = _
      simp only [getPutNe _ 11 _ _ (by decide) b]
      change ptr (put q7 11 0x4bc6a7ef) i = _
      simp only [getPutNe _ 11 _ _ (by decide) b]
      change ptr (put s 11 0xa7ef) i = _
      simp only [getPutNe _ 11 _ _ (by decide) b]
  · simp only [if_neg hi] at hinge
    let q12 := q11.setPC (addr base 12)
    let q13 := (put q12 11 1000).setPC (addr base 13)
    let q14 := (put q13 10 (ptr s 10 * 1000)).setPC (addr base 14)
    let t := q14.setPC (addr base 16)
    have step12 : Fetched (program base) q12 [plain base 12] q13 :=
      moveWideStep base 12 q12 _ .MOVZ 1000 0 11 (by decide) image live rfl (by decide +kernel) rfl
    have step13 : Fetched (program base) q13 [plain base 13] q14 := by
      refine pureStep base 13 14 q13 (put q13 10 (ptr s 10 * 1000)) _ (by decide)
        image live rfl (.dataProc3 .W64 .MADD (.gpr 10) (.gpr 10) (.gpr 11) .xzr)
        (by decide +kernel) rfl ?_ (.done _)
      change (put q13 10 (q13.readReg64 .xzr + ptr q13 10 * ptr q13 11)).advancePC = _
      have x10 : ptr q13 10 = ptr s 10 := by
        change ptr (put q12 11 1000) 10 = _
        rw [getPutNe _ 11 10 _ (by decide) (by decide)]
        exact q11a
      have x11 : ptr q13 11 = 1000 := by
        change ptr (put q12 11 1000) 11 = _
        rw [getPutSelf _ _ _ (by decide)]
      rw [x10, x11, show q13.readReg64 .xzr = 0 from rfl]
      change (put q13 10 (0#64 + ptr s 10 * 1000)).advancePC = _
      rw [BitVec.zero_add]
      exact pcAdvance base 13 _ rfl
    have step14 : Fetched (program base) q14 [plain base 14] t := by
      refine pureStep base 14 16 q14 q14 _ (by decide) image live rfl (.b 8)
        (by decide +kernel) rfl ?_ (.done _)
      exact pcJump base 14 16 q14 rfl 8 (by decide)
    refine ⟨t, ?_, rfl, live, ?_, rfl, rfl, ?_⟩
    · simpa only [convertOffsets, if_neg hi, List.map_append] using
        append start (append hinge (append step12 (append step13 step14)))
    · change ptr (put q13 10 (ptr s 10 * 1000)) 10 = _
      rw [getPutSelf _ _ _ (by decide), saturatedMicros, if_neg hi]
    · intro i a b
      change ptr (put q13 10 (ptr s 10 * 1000)) i = _
      simp only [getPutNe _ 10 _ _ (by decide) a]
      change ptr (put q12 11 1000) i = _
      simp only [getPutNe _ 11 _ _ (by decide) b]
      change ptr (put q9 11 limit) i = _
      simp only [getPutNe _ 11 _ _ (by decide) b]
      change ptr (put q8 11 0x89374bc6a7ef) i = _
      simp only [getPutNe _ 11 _ _ (by decide) b]
      change ptr (put q7 11 0x4bc6a7ef) i = _
      simp only [getPutNe _ 11 _ _ (by decide) b]
      change ptr (put s 11 0xa7ef) i = _
      simp only [getPutNe _ 11 _ _ (by decide) b]

private theorem choose (base : Word) (s : State) (pc : s.pc = addr base 16)
    (live : s.status = .Running) (image : HasImage base s.mem) :
    ∃ t, Fetched (program base) s ((chooseOffsets (ptr s 9 = 0)).map (plain base)) t ∧
      t.pc = addr base 21 ∧ t.status = .Running ∧
      ptr t 10 = smallerNonzero (ptr s 9) (ptr s 10) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ ∀ i, i ≠ 10 → ptr t i = ptr s i := by
  let a := ptr s 9
  let b := ptr s 10
  have jumpLocal (j : Nat)
      (h : (if a = 0 then 21 else 17) = j) :
      Fetched (program base) s [plain base 16] (s.setPC (addr base j)) := by
    refine pureStep base 16 j s s _ (by decide) image live pc (.cbz .W64 false (.gpr 9) 20)
      (by decide +kernel) ?_ ?_ (.done _)
    · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, plain, pc]
    · change (if (a == 0#64) then s.setPC (s.pc + 20) else s.advancePC) = _
      rw [← h]
      by_cases localDisabled : a = 0
      · have z : (a == 0#64) = true := beq_iff_eq.mpr localDisabled
        rw [z, if_pos rfl, if_pos localDisabled]
        exact pcJump base 16 21 s pc 20 (by decide)
      · have z : ¬((a == 0#64) = true) := fun h => localDisabled (beq_iff_eq.mp h)
        rw [if_neg z, if_neg localDisabled]
        exact pcAdvance base 16 s pc
  by_cases off : a = 0
  · let t := s.setPC (addr base 21)
    refine ⟨t, ?_, rfl, live, ?_, rfl, rfl, fun _ _ => rfl⟩
    · change Fetched (program base) s ((chooseOffsets (a = 0)).map _) t
      simpa only [chooseOffsets, if_pos off] using jumpLocal 21 (if_pos off)
    · change b = smallerNonzero a b
      rw [smallerNonzero, if_pos off]
  · let q17 := s.setPC (addr base 17)
    let q18 := (q17.setPState (cmp b 0)).setPC (addr base 18)
    let b' := if b = 0 then a else b
    let q19 := (put q18 10 b').setPC (addr base 19)
    let q20 := (q19.setPState (cmp b' a)).setPC (addr base 20)
    let result := if a.toNat < b'.toNat then a else b'
    let t := (put q20 10 result).setPC (addr base 21)
    have step17 : Fetched (program base) q17 [plain base 17] q18 := by
      refine pureStep base 17 18 q17 (q17.setPState (cmp b 0)) _ (by decide) image live rfl
        (.addSubImm .W64 .SUBS .xzr (.gpr 10) 0 false) (by decide +kernel) rfl ?_ (.done _)
      exact pcAdvance base 17 (q17.setPState (cmp b 0)) rfl
    have step18 : Fetched (program base) q18 [plain base 18] q19 := by
      refine pureStep base 18 19 q18 (put q18 10 b') _ (by decide) image live rfl
        (.condSelect .W64 .CSEL (.gpr 10) (.gpr 9) (.gpr 10) .EQ) (by decide +kernel) rfl ?_ (.done _)
      change (put q18 10 (if (cmp b 0).z then a else b)).advancePC = _
      rw [cmpZero]
      have testZero : b.toNat = (0 : Word).toNat ↔ b = 0 := BitVec.toNat_inj
      have select : (if decide (b.toNat = (0 : Word).toNat) then a else b) = b' := by
        simp only [b', decide_eq_true_eq, testZero]
      rw [select]
      exact pcAdvance base 18 _ rfl
    have q19b : ptr q19 10 = b' := getPutSelf _ _ _ (by decide)
    have q19a : ptr q19 9 = a := getPutNe q18 10 9 b' (by decide) (by decide)
    have step19 : Fetched (program base) q19 [plain base 19] q20 := by
      simpa only [q19a, q19b] using
        cmpStep base 19 q19 10 9 (by decide) image live rfl (by decide +kernel)
    have step20 : Fetched (program base) q20 [plain base 20] t := by
      refine pureStep base 20 21 q20 (put q20 10 result) _ (by decide) image live rfl
        (.condSelect .W64 .CSEL (.gpr 10) (.gpr 9) (.gpr 10) .HI) (by decide +kernel) rfl ?_ (.done _)
      change (put q20 10 (if ConditionHolds .HI (cmp b' a) then ptr q19 9 else ptr q19 10)).advancePC = _
      rw [condHI, q19a, q19b]
      simp only [decide_eq_true_eq]
      exact pcAdvance base 20 _ rfl
    refine ⟨t, ?_, rfl, live, ?_, rfl, rfl, ?_⟩
    · change Fetched (program base) s ((chooseOffsets (a = 0)).map _) t
      simpa only [chooseOffsets, if_neg off] using
        append (jumpLocal 17 (if_neg off)) (append step17 (append step18 (append step19 step20)))
    · change ptr (put q20 10 result) 10 = smallerNonzero a b
      rw [getPutSelf _ _ _ (by decide), smallerNonzero, if_neg off]
      by_cases h : b = 0
      · have irr : ¬a.toNat < a.toNat := Nat.lt_irrefl _
        simp only [result, b', if_pos h, if_neg irr, if_pos (Or.inl h : b = 0 ∨ a.toNat < b.toNat)]
      · simp only [result, b', if_neg h]
        by_cases less : a.toNat < b.toNat
        · rw [if_pos less, if_pos (Or.inr less : b = 0 ∨ a.toNat < b.toNat)]
        · rw [if_neg less, if_neg (fun x => x.elim h less)]
    · intro i h
      change ptr (put q20 10 result) i = _
      rw [getPutNe _ 10 _ _ (by decide) h]
      change ptr (put q18 10 b') i = _
      rw [getPutNe _ 10 _ _ (by decide) h]
      rfl

theorem select_equal : SelectExpected := by
  intro base s pc live image
  obtain ⟨u, first, upc, ulive, value, mem, sp, preserved⟩ := convert base s pc live image
  obtain ⟨t, rest, tpc, tlive, output, tm, ts, remain⟩ := choose base u upc ulive (mem.symm ▸ image)
  have h := preserved 9 (by decide) (by decide)
  rw [h] at rest
  refine ⟨t, ?_, tpc, tlive, ?_, tm.trans mem, ts.trans sp, ?_⟩
  · rw [List.map_append]
    exact append first rest
  · rw [output, h, value, idleWait]
  · intro i a b
    exact (remain i a).trans (preserved i a b)

end Quic.IdleReset.ARM64
