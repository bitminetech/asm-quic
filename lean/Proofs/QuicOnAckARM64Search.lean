import Expected.QuicOnAckARM64Search
import Expected.QuicOnAckARM64History
import Std.Tactic.BVDecide

namespace Quic.OnAck.ARM64

open Arm64
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem decoded (search : Search) (isSearch : search = historySearch ∨ search = recordSearch)
    (i : Fin 9) : decode (armWord (search.entry + 4 * i.val)) =
      some (searchDecoded search)[i.val]! := by
  rcases isSearch with rfl | rfl <;> decide +revert +kernel

private theorem fetchOne {base : Word} {s : State} {site : Nat} {i : Instr}
    (entryPC : s.pc = addr base site) (image : code base s.mem site)
    (decoded : decode (armWord site) = some i) :
    (program base).fetchMem s.mem s.pc = some i := by
  obtain ⟨aligned, enabled, word⟩ := image
  rw [entryPC]
  simp only [Program.fetchMem, aligned, enabled, word, decoded, Bool.not_true, if_false]
  rfl

private theorem join {p : Program} {s t u : State} {left right : List Event}
    (l : Fetched p s left t) (r : Fetched p t right u) : Fetched p s (left ++ right) u := by
  induction l with
  | done => exact r
  | next ready read step _ ih => exact .next ready read step (ih r)

private theorem runOne {base : Word} {s t : State} {site : Nat} {i : Instr}
    (ready : s.status = .Running) (pc : s.pc = addr base site)
    (image : code base s.mem site) (decoded : decode (armWord site) = some i)
    (step : (program base).evalInst i s = t) :
    Fetched (program base) s [observe s i] t :=
  .next ready (fetchOne pc image decoded) step (.done _)

private def cmp (s : State) (a b : Word) : State :=
  s.setPState (AddWithCarry64 a (~~~b) true).2

private theorem compare_carry (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have value : sum.toNat = 2^64 - b.toNat + a.toNat := by
    have ma := a.isLt
    have mb := b.isLt
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, value]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem compare_zero (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.z = decide (a.toNat = b.toNat) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  have sub : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    bv_omega
  rw [sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

private theorem adding (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  simp [BitVec.setWidth_add, BitVec.add_comm]

private theorem execCmp (p : Program) (s : State) (a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0) s =
      (cmp s (reg s a) (reg s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, State.setPState, cmp, reg]

private theorem execAddress (p : Program) (s : State) (d b i : BitVec 5) :
    p.evalInst (.addSubShift .W64 .ADD (.gpr d) (.gpr b) (.gpr i) .LSL 4) s =
      (s.writeReg64 (.gpr d) (reg s b + (reg s i <<< 4))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.writeReg, reg, adding]

private theorem execInc (p : Program) (s : State) (i : BitVec 5) :
    p.evalInst (.addSubImm .W64 .ADD (.gpr i) (.gpr i) 1 false) s =
      (s.writeReg64 (.gpr i) (reg s i + 1)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub,
    State.readReg, State.writeReg, reg, adding]

private theorem execPair (p : Program) (s : State) (a b r : BitVec 5)
    (readA : s.mem.canRead (reg s r) 8 = true)
    (readB : s.mem.canRead (reg s r + 8#64) 8 = true) :
    p.evalInst (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr r) 0)) s =
      ((s.writeReg64 (.gpr a) (s.mem.read64 (reg s r))).writeReg64
        (.gpr b) (s.mem.read64 (reg s r + 8))).advancePC := by
  unfold reg at *
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, readA, readB, State.writeReg, Memory.readSized]

private theorem atNext {base : Word} {s : State} {site : Nat} (h : s.pc = addr base site) :
    s.advancePC = s.setPC (addr base (site + 4)) := by
  simp [State.advancePC, State.setPC, addr, h, BitVec.ofNat_add, BitVec.add_assoc]

private theorem branchAt {base : Word} {s : State} {source dst : Nat} {d : Word} {cc : CondCode}
    (h : s.pc = addr base source) (offset : BitVec.ofNat 64 source + d = BitVec.ofNat 64 dst) :
    (program base).evalInst (.bCond cc d) s =
      s.setPC (if ConditionHolds cc s.pstate then addr base dst else addr base (source + 4)) := by
  change (if ConditionHolds cc s.pstate then s.setPC (s.pc + d) else s.advancePC) = _
  by_cases take : ConditionHolds cc s.pstate = true
  · simp [take, addr, h, BitVec.add_assoc, offset]
  · simp [show ConditionHolds cc s.pstate = false from Bool.eq_false_iff.mpr take, atNext h]

private theorem regsCmp (s : State) (a b : Word) (r : BitVec 5) :
    reg (cmp s a b) r = reg s r := rfl

private theorem regsPC (s : State) (pc : Word) (r : BitVec 5) :
    reg (s.setPC pc) r = reg s r := rfl

private theorem regsWrite (s : State) (r q : BitVec 5) (value : Word) (normal : r ≠ 31#5) :
    reg (s.writeReg64 (.gpr r) value) q = if q = r then value else reg s q := by
  by_cases zero : q = 31#5
  · simp [reg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, normal, Ne.symm normal, zero]
  · simp [reg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, normal, zero]

private theorem chooseCS (s : State) (a b : Word) :
    ConditionHolds .CS (cmp s a b).pstate = decide (b.toNat ≤ a.toNat) := compare_carry a b

private theorem chooseCC (s : State) (a b : Word) :
    ConditionHolds .CC (cmp s a b).pstate = decide (a.toNat < b.toNat) := by
  change Bool.not ((AddWithCarry64 a (~~~b) true).2.c) = _
  rw [compare_carry]
  by_cases h : b.toNat ≤ a.toNat
  · simp [h, Nat.not_lt_of_ge h]
  · simp [h, Nat.lt_of_not_ge h]

private theorem chooseHI (s : State) (a b : Word) :
    ConditionHolds .HI (cmp s a b).pstate = decide (b.toNat < a.toNat) := by
  change ((AddWithCarry64 a (~~~b) true).2.c && Bool.not ((AddWithCarry64 a (~~~b) true).2.z)) = _
  rw [compare_carry, compare_zero]
  by_cases order : b.toNat ≤ a.toNat <;> by_cases eqn : a.toNat = b.toNat <;>
    simp_all <;> omega

private theorem loopStep {base : Word} {search : Search}
    (isSearch : search = historySearch ∨ search = recordSearch)
    (i : Fin 9) (s t : State) (ready : s.status = .Running)
    (pc : s.pc = addr base (search.entry + 4 * i.val))
    (image : ∀ k : Fin 9, code base s.mem (search.entry + 4 * k.val))
    {op : Instr} (opEq : op = (searchDecoded search)[i.val]!)
    (step : (program base).evalInst op s = t) :
    Fetched (program base) s [observe s op] t :=
  runOne ready pc (image i) (opEq ▸ decoded search isSearch i) step

/-- The test at the loop head takes the miss exit without reading a range
when the unsigned cursor reaches the range count. -/
theorem fetched_exhausted (base : Word) (search : Search) (s : State)
    (isSearch : search = historySearch ∨ search = recordSearch)
    (ready : s.status = .Running) (pc : s.pc = addr base search.entry)
    (image : ∀ k : Fin 9, code base s.mem (search.entry + 4 * k.val))
    (exhausted : (reg s 22).toNat ≤ (reg s search.cursor).toNat) :
    Fetched (program base) s [(addr base search.entry, []), (addr base (search.entry + 4), [])]
      ((cmp s (reg s search.cursor) (reg s 22)).setPC (addr base search.miss)) := by
  let t := (cmp s (reg s search.cursor) (reg s 22)).setPC (addr base (search.entry + 4))
  let a := Instr.addSubShift .W64 .SUBS .xzr (.gpr search.cursor) (.gpr 22) .LSL 0
  let delta := BitVec.ofNat 64 search.miss - BitVec.ofNat 64 (search.entry + 4)
  let b := Instr.bCond .CS delta
  have h₁ := loopStep isSearch ⟨0, by decide⟩ s t ready (by simpa using pc) image
    (op := a) rfl (by rw [execCmp, atNext (show (cmp s _ _).pc = _ from pc)])
  have h₂ := loopStep isSearch ⟨1, by decide⟩ t
    ((cmp s (reg s search.cursor) (reg s 22)).setPC (addr base search.miss))
    ready rfl image (op := b) rfl (by
      rw [branchAt (source := search.entry + 4) (dst := search.miss) (h := rfl)]
      · have take : ConditionHolds .CS t.pstate = true := by
          simpa [t, State.setPC, chooseCS] using exhausted
        rw [take]
        rfl
      · unfold delta
        bv_omega)
  simpa only [observe, a, b, pc, show t.pc = addr base (search.entry + 4) from rfl,
    List.cons_append, List.nil_append] using join h₁ h₂

/-- One fetched scan iteration before the range count is exhausted. The only
memory accesses are the two words of the selected range. -/
theorem fetched_range_iteration (base : Word) (search : Search) (s : State)
    (isSearch : search = historySearch ∨ search = recordSearch)
    (ready : s.status = .Running) (pc : s.pc = addr base search.entry)
    (image : ∀ k : Fin 9, code base s.mem (search.entry + 4 * k.val))
    (within : (reg s search.cursor).toNat < (reg s 22).toNat)
    (readLow : s.mem.canRead (searchAddr s (reg s search.cursor)) 8 = true)
    (readHigh : s.mem.canRead (searchAddr s (reg s search.cursor) + 8#64) 8 = true) :
    ∃ t events,
      Fetched (program base) s events t ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      (∀ r, r ≠ search.cursor → r ≠ search.pointer → r ≠ search.start →
        r ≠ search.finish → reg t r = reg s r) ∧
      reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 ∧ reg t search.pn = reg s search.pn ∧
      reg t search.cursor = reg s search.cursor + 1 ∧
      t.pc = addr base (if rangeContains s.mem (searchAddr s (reg s search.cursor))
        (reg s search.pn) then search.entry + 36 else search.entry) ∧
      events.length ≤ 9 ∧ events.flatMap Prod.snd =
        [(searchAddr s (reg s search.cursor), 8), (searchAddr s (reg s search.cursor) + 8, 8)] := by
  let pn := reg s search.pn
  let cursor := reg s search.cursor
  let next := cursor + 1
  let range := searchAddr s cursor
  let low := s.mem.read64 range
  let high := s.mem.read64 (range + 8)
  let c₁ := cmp s cursor (reg s 22)
  let t₁ := c₁.setPC (addr base (search.entry + 4))
  let t₂ := c₁.setPC (addr base (search.entry + 8))
  let t₃ := (t₂.writeReg64 (.gpr search.pointer) range).setPC (addr base (search.entry + 12))
  let t₄ := ((t₃.writeReg64 (.gpr search.start) low).writeReg64
    (.gpr search.finish) high).setPC (addr base (search.entry + 16))
  let t₅ := (t₄.writeReg64 (.gpr search.cursor) next).setPC (addr base (search.entry + 20))
  let t₆ := (cmp t₅ pn low).setPC (addr base (search.entry + 24))
  let t₇ := (cmp t₅ pn low).setPC (addr base (search.entry + 28))
  let t₈ := (cmp t₇ pn high).setPC (addr base (search.entry + 32))
  have wptr : search.pointer ≠ 31#5 := by rcases isSearch with rfl | rfl <;> decide
  have whigh : search.finish ≠ 31#5 := by rcases isSearch with rfl | rfl <;> decide
  have wlow : search.start ≠ 31#5 := by rcases isSearch with rfl | rfl <;> decide
  have wcursor : search.cursor ≠ 31#5 := by rcases isSearch with rfl | rfl <;> decide
  have ptr₃ : reg t₃ search.pointer = range := by simp [t₃, regsPC, regsWrite, wptr]
  have cursor₄ : reg t₄ search.cursor = cursor := by
    rcases isSearch with rfl | rfl <;>
      simp [t₄, t₃, t₂, c₁, regsPC, regsCmp, regsWrite, historySearch, recordSearch,
        wptr, wlow, whigh, cursor]
  have preserveAll (r : BitVec 5) (hc : r ≠ search.cursor) (hp : r ≠ search.pointer)
      (hs : r ≠ search.start) (hf : r ≠ search.finish) : reg t₅ r = reg s r := by
    simp [t₅, t₄, t₃, t₂, c₁, regsPC, regsCmp, regsWrite, wptr, wlow, whigh,
      wcursor, hc, hp, hs, hf]
  have preserve (r : BitVec 5)
      (preserved : r = 21 ∨ r = 22 ∨ r = search.pn) : reg t₅ r = reg s r := by
    apply preserveAll
    all_goals rcases preserved with rfl | rfl | rfl <;>
      rcases isSearch with rfl | rfl <;> decide
  have low₅ : reg t₅ search.start = low := by
    rcases isSearch with rfl | rfl <;>
      simp [t₅, t₄, regsPC, regsWrite, historySearch, recordSearch, wlow, whigh, wcursor]
  have high₅ : reg t₅ search.finish = high := by
    rcases isSearch with rfl | rfl <;>
      simp [t₅, t₄, regsPC, regsWrite, historySearch, recordSearch, whigh, wcursor]
  have cursor₅ : reg t₅ search.cursor = next := by
    simp [t₅, regsPC, regsWrite, wcursor]
  have h₁ := loopStep isSearch ⟨0, by decide⟩ s t₁ ready (by simpa using pc) image
    (op := _) rfl (by
      change (program base).evalInst (.addSubShift .W64 .SUBS .xzr
        (.gpr search.cursor) (.gpr 22) .LSL 0) s = t₁
      rw [execCmp, atNext (show c₁.pc = _ from pc)])
  have h₂ := loopStep isSearch ⟨1, by decide⟩ t₁ t₂ ready rfl image (op := _) rfl (by
    change (program base).evalInst (.bCond .CS
      (BitVec.ofNat 64 search.miss - BitVec.ofNat 64 (search.entry + 4))) t₁ = t₂
    rw [branchAt (source := search.entry + 4) (dst := search.miss) (h := rfl)]
    · have skip : ConditionHolds .CS t₁.pstate = false := by
        change ConditionHolds .CS c₁.pstate = false
        rw [chooseCS]
        exact decide_eq_false (Nat.not_le_of_lt within)
      rw [skip]
      rfl
    · bv_omega)
  have h₃ := loopStep isSearch ⟨2, by decide⟩ t₂ t₃ ready rfl image (op := _) rfl (by
    change (program base).evalInst (.addSubShift .W64 .ADD (.gpr search.pointer)
      (.gpr 21) (.gpr search.cursor) .LSL 4) t₂ = t₃
    rw [execAddress, atNext (site := search.entry + 8) (h := rfl)]
    simp only [t₂, t₃, c₁, regsPC, regsCmp, range, searchAddr, cursor])
  have h₄ := loopStep isSearch ⟨3, by decide⟩ t₃ t₄ ready rfl image (op := _) rfl (by
    change (program base).evalInst (.ldp .W64 false (.gpr search.start) (.gpr search.finish)
      (.Offset (.gpr search.pointer) 0)) t₃ = t₄
    rw [execPair _ _ _ _ _ (by simpa only [ptr₃] using readLow)
      (by simpa only [ptr₃] using readHigh), atNext (site := search.entry + 12) (h := rfl)]
    rw [ptr₃]
    rfl)
  have h₅ := loopStep isSearch ⟨4, by decide⟩ t₄ t₅ ready rfl image (op := _) rfl (by
    change (program base).evalInst
      (.addSubImm .W64 .ADD (.gpr search.cursor) (.gpr search.cursor) 1 false) t₄ = t₅
    rw [execInc, atNext (site := search.entry + 16) (h := rfl), cursor₄])
  have h₆ := loopStep isSearch ⟨5, by decide⟩ t₅ t₆ ready rfl image (op := _) rfl (by
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr
      (.gpr search.pn) (.gpr search.start) .LSL 0) t₅ = t₆
    rw [execCmp, atNext (site := search.entry + 20) (h := rfl), preserve _ (Or.inr (Or.inr rfl)), low₅])
  have offset₆ : BitVec.ofNat 64 (search.entry + 24) + (-24#64) = BitVec.ofNat 64 search.entry := by
    rw [BitVec.ofNat_add]
    bv_omega
  have offset₈ : BitVec.ofNat 64 (search.entry + 32) + (-32#64) = BitVec.ofNat 64 search.entry := by
    rw [BitVec.ofNat_add]
    bv_omega
  have h₇ := loopStep isSearch ⟨6, by decide⟩ t₆
    ((cmp t₅ pn low).setPC (addr base (if pn.toNat < low.toNat then search.entry else search.entry + 28)))
    ready rfl image (op := _) rfl (by
      change (program base).evalInst (.bCond .CC (-24#64)) t₆ = _
      rw [branchAt (source := search.entry + 24) rfl offset₆]
      change t₆.setPC (if ConditionHolds .CC (cmp t₅ pn low).pstate then _ else _) = _
      rw [chooseCC]
      by_cases lt : pn.toNat < low.toNat <;> simp [lt, State.setPC, t₆])
  let tc := (cmp t₅ pn low).setPC (addr base search.entry)
  by_cases tooSmall : pn.toNat < low.toNat
  · simp only [tooSmall, if_true] at h₇
    have exec := join h₁ (join h₂ (join h₃ (join h₄ (join h₅ (join h₆ h₇)))))
    refine ⟨tc, _, exec, ready, rfl, rfl, preserveAll, preserve 21 (Or.inl rfl),
      preserve 22 (Or.inr (Or.inl rfl)), preserve search.pn (Or.inr (Or.inr rfl)),
      cursor₅, ?_, by simp, ?_⟩
    · have gate : rangeContains s.mem range pn = false :=
        decide_eq_false (fun h => Nat.not_le_of_lt tooSmall h.1)
      change addr base search.entry = addr base (if rangeContains s.mem range pn then _ else _)
      simp [gate]
    · simp [observe, searchDecoded, ptr₃, BitVec.add_zero, range, cursor]
  · simp only [tooSmall, if_false] at h₇
    have h₈ := loopStep isSearch ⟨7, by decide⟩ t₇ t₈ ready rfl image (op := _) rfl (by
      change (program base).evalInst (.addSubShift .W64 .SUBS .xzr
        (.gpr search.pn) (.gpr search.finish) .LSL 0) t₇ = t₈
      rw [execCmp, atNext (site := search.entry + 28) (h := rfl)]
      simp only [t₇, regsPC, regsCmp, preserve _ (Or.inr (Or.inr rfl)), high₅]
      rfl)
    let tf := (cmp t₇ pn high).setPC (addr base (if high.toNat < pn.toNat then search.entry
      else search.entry + 36))
    have h₉ := loopStep isSearch ⟨8, by decide⟩ t₈ tf ready rfl image (op := _) rfl (by
      change (program base).evalInst (.bCond .HI (-32#64)) t₈ = _
      rw [branchAt (source := search.entry + 32) rfl offset₈]
      change t₈.setPC (if ConditionHolds .HI (cmp t₇ pn high).pstate then _ else _) = _
      rw [chooseHI]
      by_cases gt : high.toNat < pn.toNat <;> simp [gt, tf, State.setPC, t₈])
    have exec := join h₁ (join h₂ (join h₃ (join h₄ (join h₅ (join h₆ (join h₇ (join h₈ h₉)))))))
    refine ⟨tf, _, exec, ready, rfl, rfl, preserveAll, preserve 21 (Or.inl rfl),
      preserve 22 (Or.inr (Or.inl rfl)), preserve search.pn (Or.inr (Or.inr rfl)),
      cursor₅, ?_, by simp, ?_⟩
    · have hlow := Nat.le_of_not_gt tooSmall
      by_cases hhigh : high.toNat < pn.toNat
      · have gate : rangeContains s.mem range pn = false :=
          decide_eq_false (fun h => Nat.not_le_of_lt hhigh h.2)
        change addr base (if high.toNat < pn.toNat then _ else _) =
          addr base (if rangeContains s.mem range pn then _ else _)
        simp [hhigh, gate]
      · have gate : rangeContains s.mem range pn = true :=
          decide_eq_true ⟨hlow, Nat.le_of_not_gt hhigh⟩
        change addr base (if high.toNat < pn.toNat then _ else _) =
          addr base (if rangeContains s.mem range pn then _ else _)
        simp [hhigh, gate]
    · simp [observe, searchDecoded, ptr₃, BitVec.add_zero, range, cursor]

private theorem cursor_as_word (s : State) (search : Search) (index : Nat)
    (h : (reg s search.cursor).toNat = index) : reg s search.cursor = BitVec.ofNat 64 index := by
  rw [← h]
  simp

private theorem cursor_increases (w : Word) (bound : w.toNat + 1 < 2 ^ 64) :
    (w + 1).toNat = w.toNat + 1 := by
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt bound]

private theorem rangeReads_cons (ranges : Word) (index n : Nat) :
    rangeReads ranges index (n + 1) =
      [(rangeAddress ranges index, 8), (rangeAddress ranges index + 8, 8)] ++
        rangeReads ranges (index + 1) n := by
  unfold rangeReads
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem firstRange_bound {m : Memory} {ranges pn : Word} {start fuel i : Nat}
    (hit : firstRange m ranges pn start fuel = some i) :
    start ≤ i ∧ i < start + fuel := by
  induction fuel generalizing start with
  | zero => simp [firstRange] at hit
  | succ n ih =>
    unfold firstRange at hit
    split at hit
    · simp only [Option.some.injEq] at hit
      omega
    · have h := ih hit
      omega

theorem fetched_range_search : RangeSearchExpected := by
  intro base search fuel s isSearch ready pc image count readable
  induction fuel generalizing s with
  | zero =>
    let done := (cmp s (reg s search.cursor) (reg s 22)).setPC (addr base search.miss)
    have ran := fetched_exhausted base search s isSearch ready pc image (by omega)
    refine ⟨done, _, ran, ready, rfl, rfl, (by intros; rfl), rfl, rfl, rfl, ?_, rfl, by simp, ?_⟩
    · simpa [firstRange, done, regsPC, regsCmp] using count
    · simp [firstRange, rangeReads]
  | succ n ih =>
    let i := (reg s search.cursor).toNat
    let a := searchAddr s (reg s search.cursor)
    have adr : a = rangeAddress (reg s 21) i := by
      change reg s 21 + (reg s search.cursor <<< 4) = reg s 21 + (BitVec.ofNat 64 i <<< 4)
      rw [show reg s search.cursor = BitVec.ofNat 64 i from cursor_as_word s search i rfl]
    obtain ⟨readL, readH⟩ := readable i (Nat.le_refl _) (by omega)
    obtain ⟨t, events, run, liveT, sameMem, sameSP, sameRegs, same21, same22, samePN,
      inc, endPC, steps, reads⟩ := fetched_range_iteration base search s isSearch ready pc
        image (by omega) (by change s.mem.canRead a 8 = true; rwa [adr])
        (by change s.mem.canRead (a + 8#64) 8 = true; rwa [adr])
    have next : (reg t search.cursor).toNat = i + 1 := by
      have maxCount := (reg s 22).isLt
      rw [inc, cursor_increases _ (by omega)]
    have readsOne : events.flatMap Prod.snd =
        [(rangeAddress (reg s 21) i, 8), (rangeAddress (reg s 21) i + 8, 8)] :=
      adr ▸ reads
    by_cases matched : rangeContains s.mem a (reg s search.pn) = true
    · have matchedAt : rangeContains s.mem (rangeAddress (reg s 21) i) (reg s search.pn) = true :=
        adr ▸ matched
      have hit : firstRange s.mem (reg s 21) (reg s search.pn) i (n + 1) = some i := by
        rw [firstRange, matchedAt]
        rfl
      refine ⟨t, events, run, liveT, sameMem, sameSP, sameRegs, same21, same22, samePN, ?_, ?_, ?_, ?_⟩
      · change (reg t search.cursor).toNat = (firstRange s.mem (reg s 21) (reg s search.pn)
          i (n + 1)).elim (reg s 22).toNat (· + 1)
        rw [hit]
        exact next
      · change t.pc = addr base ((firstRange s.mem (reg s 21) (reg s search.pn)
          i (n + 1)).elim search.miss (fun _ => search.entry + 36))
        rw [hit]
        change t.pc = addr base (if rangeContains s.mem a (reg s search.pn) then
          search.entry + 36 else search.entry) at endPC
        rwa [matched] at endPC
      · omega
      · change events.flatMap Prod.snd = rangeReads (reg s 21) i
          ((firstRange s.mem (reg s 21) (reg s search.pn) i (n + 1)).elim (n + 1)
            (fun hit => hit + 1 - i))
        rw [hit]
        simpa [rangeReads] using readsOne
    · have notMatched : rangeContains s.mem a (reg s search.pn) = false := Bool.eq_false_iff.mpr matched
      have pcT : t.pc = addr base search.entry := by
        change t.pc = addr base (if rangeContains s.mem a (reg s search.pn) then
          search.entry + 36 else search.entry) at endPC
        rwa [notMatched] at endPC
      have remainder : (reg t search.cursor).toNat + n = (reg t 22).toNat := by
        rw [next, same22]
        omega
      have readMore : ∀ j, (reg t search.cursor).toNat ≤ j → j < (reg t 22).toNat →
          t.mem.canRead (rangeAddress (reg t 21) j) 8 = true ∧
            t.mem.canRead (rangeAddress (reg t 21) j + 8#64) 8 = true := by
        rw [next, same22, sameMem, same21]
        intro j lo hi
        exact readable j (by omega) hi
      obtain ⟨u, rest, tailRun, liveU, memU, spU, regsU, r21, r22, rPN, cursorU, pcU, boundU, readsU⟩ :=
        ih t liveT pcT (by simpa [sameMem] using image) remainder readMore
      let tailHit := firstRange s.mem (reg s 21) (reg s search.pn) (i + 1) n
      have tailEq : firstRange t.mem (reg t 21) (reg t search.pn) (reg t search.cursor).toNat n =
          tailHit := by rw [sameMem, same21, samePN, next]
      have wholeEq : firstRange s.mem (reg s 21) (reg s search.pn) i (n + 1) = tailHit := by
        have missing : rangeContains s.mem (rangeAddress (reg s 21) i) (reg s search.pn) = false :=
          adr ▸ notMatched
        rw [firstRange, missing]
        rfl
      refine ⟨u, events ++ rest, join run tailRun, liveU, memU.trans sameMem, spU.trans sameSP,
        (fun r h₁ h₂ h₃ h₄ => (regsU r h₁ h₂ h₃ h₄).trans (sameRegs r h₁ h₂ h₃ h₄)),
        r21.trans same21, r22.trans same22, rPN.trans samePN, ?_, ?_, ?_, ?_⟩
      · rwa [tailEq, same22, ← wholeEq] at cursorU
      · rwa [tailEq, ← wholeEq] at pcU
      · simp only [List.length_append]
        omega
      · change (events ++ rest).flatMap Prod.snd =
          rangeReads (reg s 21) i
            ((firstRange s.mem (reg s 21) (reg s search.pn) i (n + 1)).elim
              (n + 1) (fun hit => hit + 1 - i))
        rw [List.flatMap_append, readsOne, readsU, tailEq, same21, next, wholeEq]
        cases matchResult : tailHit with
        | none => simp [rangeReads_cons]
        | some hit =>
          have h := firstRange_bound matchResult
          have countStep : hit + 1 - i = (hit + 1 - (i + 1)) + 1 := by omega
          simp only [Option.elim_some, countStep]
          rw [rangeReads_cons]

private theorem writeOutside (m : Memory) (address value a : Word)
    (apart : ∀ i < 8, a ≠ address + BitVec.ofNat 64 i) :
    (m.write64 address value).cells a = m.cells a := by
  have h0 : a ≠ address := by simpa using apart 0 (by decide)
  have h1 := apart 1 (by decide)
  have h2 := apart 2 (by decide)
  have h3 := apart 3 (by decide)
  have h4 := apart 4 (by decide)
  have h5 := apart 5 (by decide)
  have h6 := apart 6 (by decide)
  have h7 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, if_false]

private theorem historyCodeAfterWrite (base : Word) (s : State) (value : Word)
    (image : ∀ j : Fin 5, code base s.mem (0x100 + 4 * j.val))
    (apart : historyCodeApart base s) (j : Fin 3) :
    code base (s.mem.write64 (historyInfo s) value) (0x108 + 4 * j.val) := by
  let a := addr base (0x108 + 4 * j.val)
  obtain ⟨align, execute, word⟩ := image ⟨j.val + 2, by omega⟩
  have siteEq : 0x100 + 4 * (j.val + 2) = 0x108 + 4 * j.val := by omega
  simp only [siteEq] at align execute word
  let m := s.mem.write64 (historyInfo s) value
  have h0 := writeOutside s.mem (historyInfo s) value a (by simpa using apart j 0 (by decide))
  have h1 := writeOutside s.mem (historyInfo s) value (a + 1) (apart j 1 (by decide))
  have h2 := writeOutside s.mem (historyInfo s) value (a + 2) (apart j 2 (by decide))
  have h3 := writeOutside s.mem (historyInfo s) value (a + 3) (apart j 3 (by decide))
  have h12 : (a + 1#64) + 1#64 = a + 2#64 := by bv_omega
  have h23 : (a + 2#64) + 1#64 = a + 3#64 := by bv_omega
  change m.cells a = _ at h0
  change m.cells (a + 1#64) = _ at h1
  change m.cells (a + 2#64) = _ at h2
  change m.cells (a + 3#64) = _ at h3
  refine ⟨align, ?_, ?_⟩
  · change m.canExec a 4 = true
    change s.mem.canExec a 4 = true at execute
    simpa only [Memory.canExec, Memory.allPerm, Memory.perm, h0, h1, h2, h3, h12, h23]
      using execute
  · change m.read32 a = armWord (0x108 + 4 * j.val)
    change s.mem.read32 a = _ at word
    simpa only [Memory.read32, Memory.read8, BitVec.add_zero, h0, h1, h2, h3] using word

private theorem subtracting (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  bv_omega

private theorem execSubOne (p : Program) (s : State) (i : BitVec 5) :
    p.evalInst (.addSubImm .W64 .SUB (.gpr i) (.gpr i) 1 false) s =
      (s.writeReg64 (.gpr i) (reg s i - 1)).advancePC := by
  change (s.writeReg64 (.gpr i) (AddWithCarry64 (reg s i) (~~~1#64) true).1).advancePC = _
  rw [subtracting]
  rfl

private theorem execAdd24 (p : Program) (s : State) (i : BitVec 5) :
    p.evalInst (.addSubImm .W64 .ADD (.gpr i) (.gpr i) 24 false) s =
      (s.writeReg64 (.gpr i) (reg s i + 24)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
    reg, adding]

private theorem execMark (p : Program) (s : State) :
    p.evalInst (.logicalImm .W64 .ORR (.gpr 11) (.gpr 11) 4) s =
      (s.writeReg64 (.gpr 11) (reg s 11 ||| 4)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalLogical, State.readReg, State.writeReg, reg]

private theorem execHistoryStore (p : Program) (s : State)
    (write : s.mem.canWrite (historyInfo s) 8 = true) :
    p.evalInst (.str .X64 (.gpr 11) (.Offset (.gpr 9) 16)) s =
      (s.setMem (s.mem.write64 (historyInfo s) (reg s 11))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, historyInfo, reg] at write ⊢
  simp [write]

private theorem historyAdvance (base : Word) (s : State) (ready : s.status = .Running)
    (pc : s.pc = addr base 0x108) (image : ∀ j : Fin 3, code base s.mem (0x108 + 4 * j.val)) :
    let p := (s.writeReg64 (.gpr 9) (reg s 9 + 24)).setPC (addr base 0x10c)
    let q := (p.writeReg64 (.gpr 10) (reg s 10 - 1)).setPC (addr base 0x110)
    Fetched (program base) s [(addr base 0x108, []), (addr base 0x10c, []), (addr base 0x110, [])]
      (q.setPC (addr base 0xc0)) := by
  intro p q
  let inc := Instr.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 24 false
  let dec := Instr.addSubImm .W64 .SUB (.gpr 10) (.gpr 10) 1 false
  let jump := Instr.b (-80)
  have h₁ := runOne ready pc (image ⟨0, by decide⟩)
    (i := inc) (by decide +kernel) (t := p) (by rw [execAdd24, atNext (site := 0x108)
      (h := show (s.writeReg64 (.gpr 9) (reg s 9 + 24)).pc = _ from pc)])
  have h₂ := runOne (show p.status = .Running from ready) (show p.pc = addr base 0x10c from rfl)
    (image ⟨1, by decide⟩) (i := dec) (by decide +kernel) (t := q) (by
      rw [execSubOne, atNext (site := 0x10c) (h := rfl)]
      simp [q, p, regsPC, regsWrite])
  have h₃ := runOne (show q.status = .Running from ready) (show q.pc = addr base 0x110 from rfl)
    (image ⟨2, by decide⟩) (i := jump) (by decide +kernel)
    (t := q.setPC (addr base 0xc0)) (by
      change q.setPC (q.pc + (-80#64)) = q.setPC (addr base 0xc0)
      change q.setPC (addr base 0x110 + (-80#64)) = q.setPC (addr base 0xc0)
      simp [addr, BitVec.add_assoc])
  simpa [observe, inc, dec, jump, pc, show p.pc = addr base 0x10c from rfl,
    show q.pc = addr base 0x110 from rfl] using join h₁ (join h₂ h₃)

private def historyAdvanceState (base : Word) (s : State) : State :=
  ((s.writeReg64 (.gpr 9) (reg s 9 + 24)).writeReg64
    (.gpr 10) (reg s 10 - 1)).setPC (addr base 0xc0)

theorem fetched_history_suffix : HistorySuffixExpected := by
  intro base s marked ready pc image writable
  cases marked with
  | false =>
    have run := historyAdvance base s ready pc fun j => by
      have h := image ⟨j.val + 2, by omega⟩
      simpa only [show 0x100 + 4 * (j.val + 2) = 0x108 + 4 * j.val by omega] using h
    refine ⟨historyAdvanceState base s, _, run, rfl, ready, rfl, rfl, ?_, ?_, ?_, by simp⟩
    · simp [historyAdvanceState, regsPC, regsWrite]
    · simp [historyAdvanceState, regsPC, regsWrite]
    · intro r h₉ h₁₀ _
      simp [historyAdvanceState, regsPC, regsWrite, h₉, h₁₀]
  | true =>
    obtain ⟨write, apart⟩ := writable rfl
    let mark := Instr.logicalImm .W64 .ORR (.gpr 11) (.gpr 11) 4
    let store := Instr.str .X64 (.gpr 11) (.Offset (.gpr 9) 16)
    let p := (s.writeReg64 (.gpr 11) (reg s 11 ||| 4)).setPC (addr base 0x104)
    let q := (p.setMem (s.mem.write64 (historyInfo s) (reg s 11 ||| 4))).setPC (addr base 0x108)
    have hp := runOne ready (show s.pc = addr base 0x100 from pc)
      (image ⟨0, by decide⟩) (i := mark) (by decide +kernel) (t := p)
      (by rw [execMark, atNext (site := 0x100)
        (h := show (s.writeReg64 (.gpr 11) (reg s 11 ||| 4)).pc = _ from pc)])
    have sameInfo : historyInfo p = historyInfo s := by simp [historyInfo, p, regsPC, regsWrite]
    have changed11 : reg p 11 = reg s 11 ||| 4 := by simp [p, regsPC, regsWrite]
    have writes : p.mem.canWrite (historyInfo p) 8 = true := by rwa [sameInfo]
    have hq := runOne (show p.status = .Running from ready) (show p.pc = addr base 0x104 from rfl)
      (image ⟨1, by decide⟩) (i := store) (by decide +kernel) (t := q) (by
        rw [execHistoryStore _ _ writes, atNext (site := 0x104) (h := rfl)]
        rw [sameInfo, changed11]
        rfl)
    have adv := historyAdvance base q ready rfl (fun j => historyCodeAfterWrite base s _ image apart j)
    have run := join hp (join hq adv)
    refine ⟨historyAdvanceState base q, _, run, rfl, ready, rfl, rfl, ?_, ?_, ?_, by simp⟩
    · have h : reg q 9 = reg s 9 := by
        change reg (s.writeReg64 (.gpr 11) (reg s 11 ||| 4)) 9 = reg s 9
        simp [regsWrite]
      simp [historyAdvanceState, regsPC, regsWrite]
      exact h
    · have h : reg q 10 = reg s 10 := by
        change reg (s.writeReg64 (.gpr 11) (reg s 11 ||| 4)) 10 = reg s 10
        simp [regsWrite]
      simp [historyAdvanceState, regsPC, regsWrite]
      exact h
    · intro r h₉ h₁₀ h₁₁
      simp [historyAdvanceState, regsPC, regsWrite, h₉, h₁₀]
      change reg (s.writeReg64 (.gpr 11) (reg s 11 ||| 4)) r = reg s r
      simp [regsWrite, h₁₁]

private theorem execHistoryLoad (p : Program) (s : State) (dst : BitVec 5) (off : Word)
    (readable : s.mem.canRead (reg s 9#5 + off) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr 9) off)) s =
      (s.writeReg64 (.gpr dst) (s.mem.read64 (reg s 9#5 + off))).advancePC := by
  unfold reg at *
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, Memory.readSized, readable, State.writeReg]

private theorem execSpaceMask (p : Program) (s : State) :
    p.evalInst (.logicalImm .W64 .AND (.gpr 12) (.gpr 11) 3) s =
      (s.writeReg64 (.gpr 12) (reg s 11 &&& 3)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalLogical, State.readReg, State.writeReg, reg]

theorem fetched_history_prefix : HistoryPrefixExpected := by
  intro base s ready pc image readInfo readNumber
  let branch := Instr.cbz .W64 false (.gpr 10) 84
  have fetchBranch : decode (armWord 0xc0) = some branch := by decide +kernel
  by_cases empty : reg s 10#5 = 0#64
  · let done := s.setPC (addr base 0x114)
    have step := runOne ready pc (image ⟨0, by decide⟩) fetchBranch (t := done) (by
      change (if (reg s 10#5 == 0#64) then s.setPC (s.pc + 84#64) else s.advancePC) = _
      rw [show (reg s 10#5 == 0#64) = true by simp [empty], pc]
      simp [done, addr, BitVec.add_assoc])
    refine ⟨done, _, step, ready, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [done, State.setPC, empty]
    · intros; rfl
    · simp [empty]
    · simp [empty]
    · simp [empty]
  · let num := s.mem.read64 (reg s 9)
    let info := s.mem.read64 (historyInfo s)
    let space := historyRowSpace s
    let a := s.setPC (addr base 0xc4)
    let b := (a.writeReg64 (.gpr 11) info).setPC (addr base 0xc8)
    let c := (b.writeReg64 (.gpr 12) space).setPC (addr base 0xcc)
    let d := (cmp c space (reg s 20)).setPC (addr base 0xd0)
    have sa := runOne ready pc (image ⟨0, by decide⟩) fetchBranch (t := a) (by
      change (if (reg s 10#5 == 0#64) then s.setPC (s.pc + 84#64) else s.advancePC) = _
      rw [show (reg s 10#5 == 0#64) = false by simp [empty], atNext pc]
      rfl)
    have sb := runOne (show a.status = .Running from ready) (show a.pc = addr base 0xc4 from rfl)
      (image ⟨1, by decide⟩) (i := .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 9) 16#64))
      (by decide +kernel) (t := b) (by
        have rd : a.mem.canRead (reg a 9#5 + 16#64) 8 = true := readInfo empty
        rw [execHistoryLoad _ _ _ _ rd, atNext (site := 0xc4) (h := rfl)]
        rfl)
    have sc := runOne (show b.status = .Running from ready) (show b.pc = addr base 0xc8 from rfl)
      (image ⟨2, by decide⟩) (i := .logicalImm .W64 .AND (.gpr 12) (.gpr 11) 3)
      (by decide +kernel) (t := c) (by
        rw [execSpaceMask, atNext (site := 0xc8) (h := rfl)]
        have v : reg b 11 = info := by simp [b, regsWrite, regsPC]
        rw [v]
        rfl)
    have sd := runOne (show c.status = .Running from ready) (show c.pc = addr base 0xcc from rfl)
      (image ⟨3, by decide⟩)
      (i := .addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 20) .LSL 0)
      (by decide +kernel) (t := d) (by
        rw [execCmp, atNext (site := 0xcc) (h := rfl)]
        have v : reg c 12 = space := by simp [c, regsWrite, regsPC]
        have w : reg c 20 = reg s 20 := by simp [c, b, a, regsWrite, regsPC]
        rw [v, w])
    have preserved (r : BitVec 5) (hn₁ : r ≠ 11#5) (hn₂ : r ≠ 12#5) :
        reg d r = reg s r := by simp [d, c, b, a, regsPC, regsCmp, regsWrite, hn₁, hn₂]
    have infoReg : reg d 11 = info := by simp [d, c, b, regsPC, regsCmp, regsWrite]
    let afterBranch := d.setPC (addr base (if space = reg s 20#5 then 0xd4 else 0x108))
    have se := runOne (show d.status = .Running from ready) (show d.pc = addr base 0xd0 from rfl)
      (image ⟨4, by decide⟩) (i := .bCond .NE 56) (by decide +kernel) (t := afterBranch) (by
        rw [branchAt (source := 0xd0) (dst := 0x108) rfl (by decide +kernel)]
        change d.setPC (if !(AddWithCarry64 space (~~~(reg s 20)) true).2.z then _ else _) = _
        rw [compare_zero]
        by_cases equal : space = reg s 20
        · simp [equal, afterBranch, State.setPC]
        · have different : space.toNat ≠ (reg s 20#5).toNat :=
            fun eq => equal (BitVec.eq_of_toNat_eq eq)
          change d.setPC (if Bool.not (decide (space.toNat = (reg s 20#5).toNat)) then _ else _) = _
          simp [different, show space ≠ reg s 20#5 from equal, afterBranch, State.setPC])
    have first := join sa (join sb (join sc (join sd se)))
    by_cases same : space = reg s 20#5
    · let f := (afterBranch.writeReg64 (.gpr 12) num).setPC (addr base 0xd8)
      let t := (f.writeReg64 (.gpr 13) 0).setPC (addr base 0xdc)
      have forePC : afterBranch.pc = addr base 0xd4 := by simp [afterBranch, same, State.setPC]
      have rn : afterBranch.mem.canRead (reg afterBranch 9#5 + 0#64) 8 = true := by
        change s.mem.canRead (reg d 9#5 + 0#64) 8 = true
        rw [preserved 9#5 (by decide) (by decide), BitVec.add_zero]
        exact readNumber empty same
      have sf := runOne (show afterBranch.status = .Running from ready) forePC
        (image ⟨5, by decide⟩) (i := .ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 9) 0#64))
        (by decide +kernel) (t := f) (by
          rw [execHistoryLoad _ _ _ _ rn, atNext (site := 0xd4)
            (h := show (afterBranch.writeReg64 (.gpr 12) _).pc = _ from forePC)]
          change (afterBranch.writeReg64 (.gpr 12) (s.mem.read64 (reg d 9#5 + 0#64))).setPC _ = _
          rw [preserved 9#5 (by decide) (by decide), BitVec.add_zero]
          rfl)
      have st := runOne (show f.status = .Running from ready) (show f.pc = addr base 0xd8 from rfl)
        (image ⟨6, by decide⟩) (i := .moveWide .W64 .MOVZ (.gpr 13) 0 0)
        (by decide +kernel) (t := t) (by
          change (f.writeReg64 (.gpr 13) 0).advancePC = _
          rw [atNext (site := 0xd8) (h := rfl)])
      refine ⟨t, _, join first (join sf st), ready, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · have h : historyRowSpace s = reg s 20#5 := same
        simp [t, State.setPC, empty, h]
      · intro r h₁ h₂ h₃
        simpa [t, f, afterBranch, regsPC, regsWrite, h₂, h₃] using preserved r h₁ h₂
      · intro _
        simpa [t, f, afterBranch, regsPC, regsWrite] using infoReg
      · intros
        simp [t, f, regsPC, regsWrite, num]
      · have h : historyRowSpace s = reg s 20#5 := same
        simp [empty, h]
    · refine ⟨afterBranch, _, first, ready, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · have h : historyRowSpace s ≠ reg s 20#5 := same
        simp [afterBranch, State.setPC, empty, h, same]
      · intro r h₁ h₂ _
        exact preserved r h₁ h₂
      · intro _
        exact infoReg
      · intro _ eq
        exact False.elim (same eq)
      · have h : historyRowSpace s ≠ reg s 20#5 := same
        simp [empty, h]

theorem fetched_history_row : HistoryRowExpected := by
  intro base s ready pc nonempty imagePrefix imageSearch imageSuffix infoRead numRead ranges writes
  obtain ⟨u, headerEvents, began, readyU, memU, spU, pcU, keptU, infoU, scanU, lenU⟩ :=
    fetched_history_prefix base s ready pc imagePrefix (fun _ => infoRead) (fun _ => numRead)
  have atSuffix : ∃ v prior, Fetched (program base) s prior v ∧
      v.status = .Running ∧ v.mem = s.mem ∧ v.sp = s.sp ∧
      v.pc = addr base (if historyMatch s then 0x100 else 0x108) ∧
      reg v 9#5 = reg s 9#5 ∧ reg v 10#5 = reg s 10#5 ∧ reg v 11#5 = s.mem.read64 (historyInfo s) ∧
      reg v 20#5 = reg s 20#5 ∧ reg v 21#5 = reg s 21#5 ∧ reg v 22#5 = reg s 22#5 ∧
      prior.length ≤ 9 * (reg s 22#5).toNat + 9 := by
    by_cases same : historyRowSpace s = reg s 20#5
    · have enter : u.pc = addr base historySearch.entry := by
        simpa [nonempty, same, historySearch] using pcU
      obtain ⟨pnU, cursorU⟩ := scanU nonempty same
      have bounds : (reg u historySearch.cursor).toNat + (reg s 22#5).toNat =
          (reg u 22#5).toNat := by
        change (reg u 13#5).toNat + _ = _
        rw [cursorU, keptU 22#5 (by decide) (by decide) (by decide)]
        simp
      obtain ⟨v, scanned, ran, readyV, memV, spV, keptV, rangeV, countV, _, _, pcV, lenV, _⟩ :=
        fetched_range_search base historySearch (reg s 22#5).toNat u (.inl rfl) readyU enter
          (fun j => memU.symm ▸ imageSearch j) bounds (by
            intro i _ hi
            change i < (reg u 22#5).toNat at hi
            change u.mem.canRead (rangeAddress (reg u 21#5) i) 8 = true ∧
              u.mem.canRead (rangeAddress (reg u 21#5) i + 8#64) 8 = true
            rw [keptU 22#5 (by decide) (by decide) (by decide)] at hi
            rw [memU, keptU 21#5 (by decide) (by decide) (by decide)]
            exact ranges i hi)
      have exit : v.pc = addr base (if historyMatch s then 0x100 else 0x108) := by
        dsimp [historySearch] at pcV
        rw [memU, keptU 21#5 (by decide) (by decide) (by decide), pnU, cursorU] at pcV
        unfold historyMatch
        simp only [same, decide_true, Bool.true_and]
        have optionExit (result : Option Nat) :
            result.elim 0x108 (fun _ => 0x100) = (if result.isSome then 0x100 else 0x108) := by
          cases result <;> rfl
        exact pcV.trans (congrArg (addr base) (optionExit _))
      refine ⟨v, headerEvents ++ scanned, join began ran, readyV, memV.trans memU, spV.trans spU,
        exit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (keptV 9 (by decide) (by decide) (by decide) (by decide)).trans
          (keptU 9#5 (by decide) (by decide) (by decide))
      · exact (keptV 10 (by decide) (by decide) (by decide) (by decide)).trans
          (keptU 10#5 (by decide) (by decide) (by decide))
      · exact (keptV 11 (by decide) (by decide) (by decide) (by decide)).trans (infoU nonempty)
      · exact (keptV 20 (by decide) (by decide) (by decide) (by decide)).trans
          (keptU 20#5 (by decide) (by decide) (by decide))
      · exact rangeV.trans (keptU 21#5 (by decide) (by decide) (by decide))
      · exact countV.trans (keptU 22#5 (by decide) (by decide) (by decide))
      · rw [List.length_append]
        simp [nonempty, same] at lenU
        omega
    · refine ⟨u, headerEvents, began, readyU, memU, spU, ?_, ?_, ?_, infoU nonempty, ?_, ?_, ?_, ?_⟩
      · simpa [historyMatch, nonempty, same] using pcU
      · exact keptU 9#5 (by decide) (by decide) (by decide)
      · exact keptU 10#5 (by decide) (by decide) (by decide)
      · exact keptU 20#5 (by decide) (by decide) (by decide)
      · exact keptU 21#5 (by decide) (by decide) (by decide)
      · exact keptU 22#5 (by decide) (by decide) (by decide)
      · simp [nonempty, same] at lenU
        omega
  obtain ⟨v, prior, ran, readyV, memV, spV, pcV, rowV, countV, infoV, spaceV, rangesV, rangeCountV, lenV⟩ :=
    atSuffix
  have addressV : historyInfo v = historyInfo s := by rw [historyInfo, historyInfo, rowV]
  obtain ⟨t, rest, advanced, pcT, readyT, spT, memT, rowT, countT, keptT, lenT⟩ :=
    fetched_history_suffix base v (historyMatch s) readyV pcV
      (fun j => memV.symm ▸ imageSuffix j) (by
        intro marked
        rw [memV, addressV]
        have ⟨canWrite, apart⟩ := writes marked
        exact ⟨canWrite, by simpa only [historyCodeApart, addressV] using apart⟩)
  refine ⟨t, prior ++ rest, join ran advanced, pcT, readyT, spT.trans spV, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [memT, memV, addressV, infoV]
  · rw [rowT, rowV]
  · rw [countT, countV]
  · exact (keptT 20 (by decide) (by decide) (by decide)).trans spaceV
  · exact (keptT 21 (by decide) (by decide) (by decide)).trans rangesV
  · exact (keptT 22 (by decide) (by decide) (by decide)).trans rangeCountV
  · rw [List.length_append]
    have : rest.length ≤ 5 := by split at lenT <;> omega
    omega

theorem fetched_history_loop : HistoryLoopExpected := by
  intro base s fuel ready pc count safe
  induction fuel generalizing s with
  | zero =>
    cases safe with
    | exhausted image =>
      have zero : reg s 10#5 = 0#64 := BitVec.eq_of_toNat_eq count
      let t := s.setPC (addr base 0x114)
      have ran := runOne ready pc image
        (i := .cbz .W64 false (.gpr 10) 84#64) (by decide +kernel) (t := t) (by
          change (if (reg s 10#5 == 0#64) then s.setPC (s.pc + 84#64) else s.advancePC) = _
          rw [show (reg s 10#5 == 0#64) = true by simp [zero], pc]
          simp [t, addr, BitVec.add_assoc])
      exact ⟨t, _, ran, rfl, ready, rfl, rfl, (regsPC _ _ _).trans zero,
        regsPC _ _ _, regsPC _ _ _, regsPC _ _ _, by simp⟩
  | succ n ih =>
    cases safe with
    | row imagePrefix imageSearch imageSuffix infoRead numRead ranges writes tail =>
      have nonempty : reg s 10#5 ≠ 0#64 := by
        intro zero
        rw [zero] at count
        change 0 = n + 1 at count
        omega
      obtain ⟨u, before, ran, pcU, readyU, spU, memU, rowU, countU, spaceU, rangesU, sizeU, lenU⟩ :=
        fetched_history_row base s ready pc nonempty imagePrefix imageSearch imageSuffix
          infoRead numRead ranges (by
            intro marked
            simp only [historyMatch, Bool.and_eq_true, decide_eq_true_eq] at marked
            exact writes marked.1 marked.2)
      have nextMem : u.mem = markRow s.mem (reg s 9#5) (reg s 20#5) (reg s 21#5) (reg s 22#5) := by
        simpa only [historyMatch, historyInfo, historyRowSpace, Bool.and_eq_true, decide_eq_true_eq,
          markRow] using memU
      have nextCount : (reg u 10#5).toNat = n := by
        rw [countU]
        change (reg s 10#5 - 1#64).toNat = n
        have lt := (reg s 10#5).isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have nextSafe : HistorySafe base (reg u 20#5) (reg u 21#5) (reg u 22#5) n (reg u 9#5) u.mem := by
        rw [spaceU, rangesU, sizeU, rowU, nextMem]
        exact tail
      obtain ⟨t, after, finished, pcT, readyT, spT, memT, countT, spaceT, rangesT, sizeT, lenT⟩ :=
        ih u readyU pcU nextCount nextSafe
      refine ⟨t, before ++ after, join ran finished, pcT, readyT, spT.trans spU, ?_, countT,
        spaceT.trans spaceU, rangesT.trans rangesU, sizeT.trans sizeU, ?_⟩
      · rw [memT, spaceU, rangesU, sizeU, rowU, nextMem]
        rfl
      · rw [sizeU] at lenT
        rw [List.length_append, Nat.mul_succ]
        omega

theorem fetched_empty_batch : EmptyBatchExpected := by
  intro base s firstHandshake ready pc batch image imageTBZ
  let takeZero := Instr.cbz .W64 false (.gpr 25) 300#64
  have decodedZero : decode (armWord 0x1d4) = some takeZero := by decide +kernel
  cases firstHandshake with
  | false =>
    let t := s.setPC (addr base 0x300)
    have empty : reg s 25#5 = 0#64 := batch
    have step := runOne ready pc (image ⟨0, by decide⟩) decodedZero (t := t) (by
      change (if (reg s 25#5 == 0#64) then s.setPC (s.pc + 300#64) else s.advancePC) = _
      rw [show (reg s 25#5 == 0#64) = true by simp [empty], pc]
      simp [t, addr, BitVec.add_assoc])
    exact ⟨t, _, step, ready, rfl, rfl, rfl, fun _ _ => rfl, rfl⟩
  | true =>
    have marker : reg s 25#5 = 8#64 := batch
    let a := s.setPC (addr base 0x1d8)
    let b := (a.writeReg64 (.gpr 9) 0).setPC (addr base 0x1dc)
    let c := (cmp b 0 6).setPC (addr base 0x1e0)
    let d := c.setPC (addr base 0x224)
    let t := d.setPC (addr base 0x2f4)
    have sa := runOne ready pc (image ⟨0, by decide⟩) decodedZero (t := a) (by
      change (if (reg s 25#5 == 0#64) then s.setPC (s.pc + 300#64) else s.advancePC) = _
      rw [show (reg s 25#5 == 0#64) = false by simp [marker], atNext pc]
      rfl)
    have sb := runOne (show a.status = .Running from ready) (show a.pc = addr base 0x1d8 from rfl)
      (image ⟨1, by decide⟩) (i := .logicalImm .W64 .AND (.gpr 9) (.gpr 25) 6#64)
      (by decide +kernel) (t := b) (by
        have ha : reg a 25#5 = 8#64 := marker
        change (a.writeReg64 (.gpr 9) (reg a 25#5 &&& 6#64)).advancePC = _
        rw [ha, atNext (site := 0x1d8) rfl]
        rfl)
    have sc := runOne (show b.status = .Running from ready) (show b.pc = addr base 0x1dc from rfl)
      (image ⟨2, by decide⟩) (i := .addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false)
      (by decide +kernel) (t := c) (by
        have hb : reg b 9#5 = 0#64 := by simp [b, regsPC, regsWrite]
        change (cmp b (reg b 9#5) 6).advancePC = _
        rw [hb, atNext (site := 0x1dc) rfl]; rfl)
    have sd := runOne (show c.status = .Running from ready) (show c.pc = addr base 0x1e0 from rfl)
      (image ⟨3, by decide⟩) (i := .bCond .NE 68#64) (by decide +kernel) (t := d) (by
        rw [branchAt (source := 0x1e0) (dst := 0x224) rfl (by decide +kernel)]
        rfl)
    have st := runOne (show d.status = .Running from ready) (show d.pc = addr base 0x224 from rfl)
      imageTBZ (i := .tbz .W32 false (.gpr 25) 0 208#64) (by decide +kernel) (t := t) (by
        have hd : reg d 25#5 = 8#64 := by
          simpa [d, c, b, a, regsPC, regsCmp, regsWrite] using marker
        change (if (reg d 25#5).getLsbD 0 == false then d.setPC (d.pc + 208#64) else d.advancePC) = _
        rw [hd, show d.pc = addr base 0x224 from rfl]
        simp [t, addr, BitVec.add_assoc])
    refine ⟨t, _, join sa (join sb (join sc (join sd st))), ready, rfl, rfl, rfl, ?_, rfl⟩
    intro r keep
    simp [t, d, c, b, a, regsPC, regsCmp, regsWrite, keep]

private def liveTest (s : State) (info : Word) : State :=
  let mask := info &&& 0x1000000#64
  s.setPState { n := mask.msb, z := mask == 0#64, c := false, v := false }

theorem fetched_record_live_filter : RecordLiveFilterExpected := by
  intro base s ready pc image infoRead
  let info := recordInfo s
  let a := (s.writeReg64 (.gpr 9) info).setPC (addr base 0x14c)
  let b := (liveTest a info).setPC (addr base 0x150)
  let t := b.setPC (addr base (if info &&& 0x1000000#64 = 0#64 then 0x118 else 0x154))
  have sa := runOne ready pc (image ⟨0, by decide⟩)
    (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 16#64))
    (by decide +kernel) (t := a) (by
      have loaded : (program base).evalInst
          (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 16#64)) s =
          (s.writeReg64 (.gpr 9) info).advancePC := by
        unfold reg at infoRead
        simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
          checkRegSPAligned, AddrMode.baseReg, Memory.readSized, infoRead, State.writeReg,
          info, recordInfo, reg]
      rw [loaded, atNext (site := 0x148) (h := show (s.writeReg64 (.gpr 9) info).pc = _ from pc)])
  have infoA : reg a 9#5 = info := by simp [a, regsPC, regsWrite]
  have sb := runOne (show a.status = .Running from ready) (show a.pc = addr base 0x14c from rfl)
    (image ⟨1, by decide⟩) (i := .logicalImm .W64 .ANDS .xzr (.gpr 9) 0x1000000#64)
    (by decide +kernel) (t := b) (by
      have tested : (program base).evalInst (.logicalImm .W64 .ANDS .xzr (.gpr 9) 0x1000000#64) a =
          (liveTest a (reg a 9#5)).advancePC := by rfl
      rw [tested, infoA, atNext (site := 0x14c) rfl])
  have st := runOne (show b.status = .Running from ready) (show b.pc = addr base 0x150 from rfl)
    (image ⟨2, by decide⟩) (i := .bCond .EQ (-56#64)) (by decide +kernel) (t := t) (by
      rw [branchAt (source := 0x150) (dst := 0x118) rfl (by decide +kernel)]
      change b.setPC (if (info &&& 0x1000000#64) == 0#64 then _ else _) = _
      by_cases h : info &&& 0x1000000#64 = 0#64 <;> simp [t, h])
  refine ⟨t, _, join sa (join sb st), ready, rfl, rfl, rfl, infoA, ?_, rfl⟩
  intro r untouched
  have unmodified : reg t r = reg a r := rfl
  rw [unmodified]
  simp [a, regsPC, regsWrite, untouched]

theorem fetched_record_space_filter : RecordSpaceFilterExpected := by
  intro base s ready pc image numberRead
  let space := recordSpace (reg s 9#5)
  let a := (s.writeReg64 (.gpr 10) space).setPC (addr base 0x158)
  let b := (cmp a space (reg s 20#5)).setPC (addr base 0x15c)
  let c := b.setPC (addr base (if space = reg s 20#5 then 0x160 else 0x118))
  have sa := runOne ready pc (image ⟨0, by decide⟩)
    (i := .bitfield .W64 .UBFM (.gpr 10) (.gpr 9) 16 23) (by decide +kernel) (t := a) (by
      have extracted : evalBitfield .W64 .UBFM (reg s 10#5) (reg s 9#5) 16 23 = space := by rfl
      change (s.writeReg64 (.gpr 10) (evalBitfield .W64 .UBFM (reg s 10#5) (reg s 9#5) 16 23)).advancePC = _
      rw [extracted, atNext (site := 0x154) (h := show (s.writeReg64 (.gpr 10) space).pc = _ from pc)])
  have sb := runOne (show a.status = .Running from ready) (show a.pc = addr base 0x158 from rfl)
    (image ⟨1, by decide⟩) (i := .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 20) .LSL 0)
    (by decide +kernel) (t := b) (by
      rw [execCmp, atNext (site := 0x158) rfl]
      have hs : reg a 10#5 = space := by simp [a, regsPC, regsWrite]
      have hr : reg a 20#5 = reg s 20#5 := by simp [a, regsPC, regsWrite]
      change (cmp a (reg a 10#5) (reg a 20#5)).setPC _ = _
      rw [hs, hr])
  have sc := runOne (show b.status = .Running from ready) (show b.pc = addr base 0x15c from rfl)
    (image ⟨2, by decide⟩) (i := .bCond .NE (-68#64)) (by decide +kernel) (t := c) (by
      rw [branchAt (source := 0x15c) (dst := 0x118) rfl (by decide +kernel)]
      change b.setPC (if !(AddWithCarry64 space (~~~(reg s 20#5)) true).2.z then _ else _) = _
      rw [compare_zero]
      by_cases same : space = reg s 20#5
      · simp [same, c, State.setPC]
      · have different : space.toNat ≠ (reg s 20#5).toNat :=
          fun eq => same (BitVec.eq_of_toNat_eq eq)
        change b.setPC (if !(decide (space.toNat = (reg s 20#5).toNat)) then _ else _) = _
        simp [different, same, c, State.setPC])
  have began := join sa (join sb sc)
  have keptC (r : BitVec 5) (h : r ≠ 10#5) : reg c r = reg s r := by
    simp [c, b, a, regsPC, regsCmp, regsWrite, h]
  by_cases same : space = reg s 20#5
  · let pn := s.mem.read64 (reg s 0#5)
    let d := (c.writeReg64 (.gpr 10) pn).setPC (addr base 0x164)
    let t := (d.writeReg64 (.gpr 11) 0#64).setPC (addr base 0x168)
    have pcC : c.pc = addr base 0x160 := by simp [c, same, State.setPC]
    have readable : c.mem.canRead (reg c 0#5 + 0#64) 8 = true := by
      change s.mem.canRead (reg c 0#5 + 0#64) 8 = true
      rw [keptC 0#5 (by decide), BitVec.add_zero]
      exact numberRead same
    have sd := runOne (show c.status = .Running from ready) pcC (image ⟨3, by decide⟩)
      (i := .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 0) 0#64))
      (by decide +kernel) (t := d) (by
        have loaded : (program base).evalInst
            (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 0) 0#64)) c =
            (c.writeReg64 (.gpr 10) (c.mem.read64 (reg c 0#5 + 0#64))).advancePC := by
          rw [BitVec.add_zero] at readable
          unfold reg at readable
          simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
            checkRegSPAligned, AddrMode.baseReg, Memory.readSized, readable, State.writeReg, reg]
        rw [loaded, atNext (site := 0x160) (h := show (c.writeReg64 (.gpr 10) _).pc = _ from pcC),
          keptC 0#5 (by decide), BitVec.add_zero]
        rfl)
    have st := runOne (show d.status = .Running from ready) (show d.pc = addr base 0x164 from rfl)
      (image ⟨4, by decide⟩) (i := .moveWide .W64 .MOVZ (.gpr 11) 0 0)
      (by decide +kernel) (t := t) (by
        change (d.writeReg64 (.gpr 11) 0#64).advancePC = _
        rw [atNext (site := 0x164) rfl])
    refine ⟨t, _, join began (join sd st), ready, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · change addr base 0x168 = addr base (if space = reg s 20#5 then 0x168 else 0x118)
      rw [if_pos same]
    · intro r h₁₀ h₁₁
      simpa [t, d, regsPC, regsWrite, h₁₀, h₁₁] using keptC r h₁₀
    · intros
      simp [t, d, pn, regsPC, regsWrite]
    · change 5 = (if space = reg s 20#5 then 5 else 3)
      rw [if_pos same]
  · refine ⟨c, _, began, ready, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · change c.pc = addr base (if space = reg s 20#5 then 0x168 else 0x118)
      simp [c, same, State.setPC]
    · intro r h₁₀ _
      exact keptC r h₁₀
    · exact fun h => False.elim (same h)
    · change 3 = (if space = reg s 20#5 then 5 else 3)
      rw [if_neg same]

theorem fetched_record_match : RecordMatchExpected := by
  intro base s ready pc liveImage spaceImage rangeImage infoRead numberRead ranges
  obtain ⟨u, liveEvents, liveStep, readyU, memU, spU, pcU, infoU, keptU, lenU⟩ :=
    fetched_record_live_filter base s ready pc liveImage infoRead
  by_cases dead : recordInfo s &&& 0x1000000#64 = 0#64
  · refine ⟨u, liveEvents, liveStep, readyU, memU, spU, ?_, infoU, ?_, ?_, ?_⟩
    · simpa [recordMatches, dead] using pcU
    · intro r h₉ _ _ _ _ _
      exact keptU r h₉
    · simp [recordMatches, dead]
    · omega
  · have enterSpace : u.pc = addr base 0x154 := by simpa [dead] using pcU
    have spaceU : (recordSpace (reg u 9#5) = reg u 20#5) ↔
        (recordSpace (recordInfo s) = reg s 20#5) := by rw [infoU, keptU 20#5 (by decide)]
    obtain ⟨v, spaceEvents, spaceStep, readyV, memV, spV, pcV, keptV, numberV, lenV⟩ :=
      fetched_record_space_filter base u readyU enterSpace (fun j => memU.symm ▸ spaceImage j) (by
        intro same
        rw [memU, keptU 0#5 (by decide)]
        exact numberRead (spaceU.mp same))
    have sameMem : v.mem = s.mem := memV.trans memU
    have sameSP : v.sp = s.sp := spV.trans spU
    have infoV : reg v 9#5 = recordInfo s :=
      (keptV 9#5 (by decide) (by decide)).trans infoU
    have preserved (r : BitVec 5) (h₉ : r ≠ 9#5) (h₁₀ : r ≠ 10#5) (h₁₁ : r ≠ 11#5) :
        reg v r = reg s r := (keptV r h₁₀ h₁₁).trans (keptU r h₉)
    by_cases same : recordSpace (recordInfo s) = reg s 20#5
    · have enterSearch : v.pc = addr base recordSearch.entry := by
        simpa [spaceU, same, recordSearch] using pcV
      obtain ⟨pnV, cursorV⟩ := numberV (spaceU.mpr same)
      rw [memU, keptU 0#5 (by decide)] at pnV
      have rangeV := preserved 21#5 (by decide) (by decide) (by decide)
      have countV := preserved 22#5 (by decide) (by decide) (by decide)
      have countEquation : (reg v recordSearch.cursor).toNat + (reg s 22#5).toNat =
          (reg v 22#5).toNat := by
        change (reg v 11#5).toNat + _ = _
        rw [cursorV, countV]
        simp
      obtain ⟨t, searchEvents, searched, readyT, memT, spT, keptT, _, _, pnT, _, pcT, lenT, _⟩ :=
        fetched_range_search base recordSearch (reg s 22#5).toNat v (.inr rfl) readyV enterSearch
          (fun j => sameMem.symm ▸ rangeImage j) countEquation (by
            intro index _ upper
            change index < (reg v 22#5).toNat at upper
            change v.mem.canRead (rangeAddress (reg v 21#5) index) 8 = true ∧
              v.mem.canRead (rangeAddress (reg v 21#5) index + 8#64) 8 = true
            rw [countV] at upper
            rw [sameMem, rangeV]
            exact ranges index upper)
      refine ⟨t, _, join liveStep (join spaceStep searched), readyT, memT.trans sameMem,
        spT.trans sameSP, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [recordSearch] at pcT
        rw [sameMem, rangeV, pnV, cursorV] at pcT
        unfold recordMatches
        simp [dead, same]
        have optionExit (r : Option Nat) :
            r.elim 0x118 (fun _ => 0x18c) = (if r.isSome then 0x18c else 0x118) := by
          cases r <;> rfl
        exact pcT.trans (congrArg (addr base) (optionExit _))
      · exact (keptT 9#5 (by decide) (by decide) (by decide) (by decide)).trans infoV
      · intro r h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄
        exact (keptT r h₁₁ h₁₂ h₁₃ h₁₄).trans (preserved r h₉ h₁₀ h₁₁)
      · exact fun _ => pnT.trans pnV
      · rw [List.length_append, List.length_append]
        simp [spaceU, same] at lenV
        omega
    · refine ⟨v, _, join liveStep spaceStep, readyV, sameMem, sameSP, ?_, infoV, ?_, ?_, ?_⟩
      · simpa [spaceU, recordMatches, same] using pcV
      · intro r h₉ h₁₀ h₁₁ _ _ _
        exact preserved r h₉ h₁₀ h₁₁
      · simp [recordMatches, same]
      · rw [List.length_append]
        simp [spaceU, same] at lenV
        omega

/-- Every word disjoint from the history info fields retains its entry value. -/
theorem markHistory_preserves_read64 (space ranges count : Word) (fuel : Nat)
    (row target : Word) (m : Memory)
    (apart : ∀ i < fuel, ∀ k < 8, ∀ l < 8,
      target + BitVec.ofNat 64 k ≠ row + BitVec.ofNat 64 (24 * i) + 16#64 + BitVec.ofNat 64 l) :
    (markHistory space ranges count fuel row m).read64 target = m.read64 target := by
  induction fuel generalizing row m with
  | zero => rfl
  | succ n ih =>
    rw [markHistory, ih]
    · unfold markRow
      dsimp only
      split
      · have separated (k : Nat) (hk : k < 8) (l : Nat) (hl : l < 8) :
            target + BitVec.ofNat 64 k ≠ row + 16#64 + BitVec.ofNat 64 l := by
          simpa using apart 0 (by omega) k hk l hl
        let value := m.read64 (row + 16#64) ||| 4#64
        have cells (k : Nat) (hk : k < 8) :
            (m.write64 (row + 16#64) value).cells (target + BitVec.ofNat 64 k) =
              m.cells (target + BitVec.ofNat 64 k) :=
          writeOutside m (row + 16#64) value (target + BitVec.ofNat 64 k) (separated k hk)
        have h₀ := cells 0 (by decide)
        have h₁ := cells 1 (by decide)
        have h₂ := cells 2 (by decide)
        have h₃ := cells 3 (by decide)
        have h₄ := cells 4 (by decide)
        have h₅ := cells 5 (by decide)
        have h₆ := cells 6 (by decide)
        have h₇ := cells 7 (by decide)
        change (m.write64 (row + 16#64) value).read64 target = _
        simp only [Memory.read64, Memory.read8, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇]
      · rfl
    · intro i hi k hk l hl
      have rest := apart (i + 1) (by omega) k hk l hl
      have offset : row + BitVec.ofNat 64 (24 * (i + 1)) =
          row + 24#64 + BitVec.ofNat 64 (24 * i) := by
        simp only [Nat.mul_succ, BitVec.ofNat_add]
        bv_omega
      rw [offset] at rest
      exact rest

theorem fetched_rtt_flags : RTTFlagsExpected := by
  intro base s ready pc image
  let flags := reg s 25#5 &&& 6#64
  let a := (s.writeReg64 (.gpr 9) flags).setPC (addr base 0x1dc)
  let b := (cmp a flags 6).setPC (addr base 0x1e0)
  let t := b.setPC (addr base (if flags = 6#64 then 0x1e4 else 0x224))
  have sa := runOne ready pc (image ⟨0, by decide⟩)
    (i := .logicalImm .W64 .AND (.gpr 9) (.gpr 25) 6#64) (by decide +kernel) (t := a) (by
      change (s.writeReg64 (.gpr 9) flags).advancePC = _
      rw [atNext (site := 0x1d8) (h := show (s.writeReg64 (.gpr 9) flags).pc = _ from pc)])
  have sb := runOne (show a.status = .Running from ready) (show a.pc = addr base 0x1dc from rfl)
    (image ⟨1, by decide⟩) (i := .addSubImm .W64 .SUBS .xzr (.gpr 9) 6 false)
    (by decide +kernel) (t := b) (by
      have hf : reg a 9#5 = flags := by simp [a, regsPC, regsWrite]
      change (cmp a (reg a 9#5) 6).advancePC = _
      rw [hf, atNext (site := 0x1dc) rfl])
  have st := runOne (show b.status = .Running from ready) (show b.pc = addr base 0x1e0 from rfl)
    (image ⟨2, by decide⟩) (i := .bCond .NE 68#64) (by decide +kernel) (t := t) (by
      rw [branchAt (source := 0x1e0) (dst := 0x224) rfl (by decide +kernel)]
      change b.setPC (if !(AddWithCarry64 flags (~~~6#64) true).2.z then _ else _) = _
      rw [compare_zero]
      by_cases both : flags = 6#64
      · simp [both, t]
      · have different : flags.toNat ≠ 6 := fun eq => both (BitVec.eq_of_toNat_eq eq)
        change b.setPC (if !(decide (flags.toNat = (6#64).toNat)) then _ else _) = _
        simp [different, both, t])
  refine ⟨t, _, join sa (join sb st), ready, rfl, rfl, rfl, ?_, rfl⟩
  intro r untouched
  simp [t, b, a, regsPC, regsCmp, regsWrite, untouched]

private def clockFlags (s : State) (now : Word) : State :=
  s.setPState (AddWithCarry64 now 1 false).2

theorem fetched_rtt_clock : RTTClockExpected := by
  intro base s ready pc image
  let now := reg s 9#5
  let sent := reg s 10#5
  let a := (clockFlags s now).setPC (addr base 0x1f0)
  let b := a.setPC (addr base (if now = 18446744073709551615#64 then 0x224 else 0x1f4))
  have sa := runOne ready pc (image ⟨0, by decide⟩)
    (i := .addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) (by decide +kernel) (t := a) (by
      change (clockFlags s now).advancePC = a
      rw [atNext (site := 0x1ec) (h := show (clockFlags s now).pc = _ from pc)])
  have unsetFlag : ConditionHolds .EQ a.pstate = decide (now = 18446744073709551615#64) := by
    change ((AddWithCarry64 now 1 false).1 == 0#64) = _
    rw [adding]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    bv_omega
  have sb := runOne (show a.status = .Running from ready) (show a.pc = addr base 0x1f0 from rfl)
    (image ⟨1, by decide⟩) (i := .bCond .EQ 52#64) (by decide +kernel) (t := b) (by
      rw [branchAt (source := 0x1f0) (dst := 0x224) rfl (by decide +kernel), unsetFlag]
      by_cases unset : now = 18446744073709551615#64 <;> simp [b, unset])
  have began := join sa sb
  by_cases unset : now = 18446744073709551615#64
  · refine ⟨b, _, began, ready, rfl, rfl, ?_, fun _ _ => rfl, ?_, ?_⟩
    · change b.pc = addr base (if now ≠ 18446744073709551615#64 ∧ sent.toNat ≤ now.toNat then 0x1fc else 0x224)
      simp [b, State.setPC, unset]
    · exact fun h => False.elim (h unset)
    · change 2 = (if now = 18446744073709551615#64 then 2 else 4)
      rw [if_pos unset]
  · let c := (cmp (b.writeReg64 (.gpr 9) (now - sent)) now sent).setPC (addr base 0x1f8)
    let t := c.setPC (addr base (if sent.toNat ≤ now.toNat then 0x1fc else 0x224))
    have pcB : b.pc = addr base 0x1f4 := by simp [b, State.setPC, unset]
    have sc := runOne (show b.status = .Running from ready) pcB (image ⟨2, by decide⟩)
      (i := .addSubShift .W64 .SUBS (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0)
      (by decide +kernel) (t := c) (by
        have evaluated : (program base).evalInst
            (.addSubShift .W64 .SUBS (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) b =
            (cmp (b.writeReg64 (.gpr 9) (AddWithCarry64 now (~~~sent) true).1) now sent).advancePC := by
          have hn : reg b 9#5 = now := rfl
          have hs : reg b 10#5 = sent := rfl
          unfold reg at hn hs
          simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
            State.readReg, State.writeReg, cmp, hn, hs]
        rw [evaluated]
        rw [subtracting, atNext (site := 0x1f4)
          (h := show (cmp (b.writeReg64 (.gpr 9) _) now sent).pc = _ from pcB)])
    have st := runOne (show c.status = .Running from ready) (show c.pc = addr base 0x1f8 from rfl)
      (image ⟨3, by decide⟩) (i := .bCond .CC 44#64) (by decide +kernel) (t := t) (by
        rw [branchAt (source := 0x1f8) (dst := 0x224) rfl (by decide +kernel)]
        have before : ConditionHolds .CC c.pstate = decide (now.toNat < sent.toNat) := chooseCC b now sent
        rw [before]
        by_cases ordered : sent.toNat ≤ now.toNat
        · simp [ordered, Nat.not_lt_of_ge ordered, t]
        · simp [ordered, Nat.lt_of_not_ge ordered, t])
    refine ⟨t, _, join began (join sc st), ready, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · change t.pc = addr base (if now ≠ 18446744073709551615#64 ∧ sent.toNat ≤ now.toNat then 0x1fc else 0x224)
      simp [t, State.setPC, unset]
    · intro r untouched
      have rb : reg b r = reg s r := rfl
      simpa [t, c, regsPC, regsWrite, regsCmp, untouched] using rb
    · intro _
      simp [t, c, regsPC, regsWrite, regsCmp, now, sent]
    · change 4 = (if now = 18446744073709551615#64 then 2 else 4)
      rw [if_neg unset]

theorem fetched_rtt_guard : RTTGuardExpected := by
  intro base s ready pc image readable
  obtain ⟨u, prefixEvents, began, readyU, memU, spU, pcU, keptU, lenU⟩ :=
    fetched_rtt_flags base s ready pc (fun j => image ⟨j.val, by omega⟩)
  change u.pc = addr base (if rttFlags s then 0x1e4 else 0x224) at pcU
  by_cases both : rttFlags s
  · obtain ⟨nowRead, spAligned, sentRead⟩ := readable both
    let v := (u.writeReg64 (.gpr 9) (rttNow s)).setPC (addr base 0x1e8)
    let w := (v.writeReg64 (.gpr 10) (rttSent s)).setPC (addr base 0x1ec)
    have pcLoad : u.pc = addr base 0x1e4 := by simpa only [both, if_true] using pcU
    have readU : u.mem.canRead (reg u 27#5 + 0xd0#64) 8 = true := by
      rwa [memU, keptU 27#5 (by decide)]
    have loadNow := runOne readyU pcLoad (image ⟨3, by decide⟩ |> (memU.symm ▸ ·))
      (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 0xd0#64)) (by decide +kernel) (t := v) (by
        have evaluated : (program base).evalInst
            (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 0xd0#64)) u =
            (u.writeReg64 (.gpr 9) (u.mem.read64 (reg u 27#5 + 0xd0#64))).advancePC := by
          unfold reg at readU
          simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
            AddrMode.baseReg, Memory.readSized, readU, State.writeReg, reg]
        rw [evaluated, memU, keptU 27#5 (by decide), atNext (site := 0x1e4)
          (h := show (u.writeReg64 (.gpr 9) _).pc = _ from pcLoad)]
        rfl)
    have memV : v.mem = s.mem := memU
    have spV : v.sp = s.sp := spU
    have alignV : v.spAligned = true := by
      unfold State.spAligned
      rw [spV]
      exact spAligned
    have readV : v.mem.canRead v.sp 8 = true := by rwa [memV, spV]
    have loadSent := runOne (show v.status = .Running from readyU) (show v.pc = addr base 0x1e8 from rfl)
      (memV.symm ▸ image ⟨4, by decide⟩)
      (i := .ldr .W64 .X64 false (.gpr 10) (.Offset .sp 0#64)) (by decide +kernel) (t := w) (by
        have evaluated : (program base).evalInst (.ldr .W64 .X64 false (.gpr 10) (.Offset .sp 0#64)) v =
            (v.writeReg64 (.gpr 10) (v.mem.read64 v.sp)).advancePC := by
          simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
            AddrMode.baseReg, Memory.readSized, readV, alignV, State.writeReg, State.readReg64]
        rw [evaluated, memV, spV, atNext (site := 0x1e8) rfl]
        rfl)
    have nowW : reg w 9#5 = rttNow s := by simp [w, v, regsPC, regsWrite]
    have sentW : reg w 10#5 = rttSent s := by simp [w, regsPC, regsWrite]
    have memW : w.mem = s.mem := memV
    obtain ⟨t, gateEvents, gated, readyT, memT, spT, pcT, keptT, sub, lenT⟩ :=
      fetched_rtt_clock base w readyU rfl (fun j => by
        rw [memW]
        have offset : 0x1ec + 4 * j.val = 0x1d8 + 4 * (j.val + 5) := by omega
        exact offset.symm ▸ image ⟨j.val + 5, by omega⟩)
    refine ⟨t, _, join began (join loadNow (join loadSent gated)), readyT,
      memT.trans memW, spT.trans spV, ?_, ?_, ?_, ?_⟩
    · rw [nowW, sentW] at pcT
      simpa [rttEligible, both] using pcT
    · intro r h₉ h₁₀
      exact (keptT r h₉).trans (by
        simpa [w, v, regsPC, regsWrite, h₉, h₁₀] using keptU r h₉)
    · intro eligible
      rw [nowW, sentW] at sub
      exact sub eligible.2.1
    · simp only [List.length_append, List.length_cons, List.length_nil]
      split at lenT <;> omega
  · have skip : u.pc = addr base 0x224 := by simpa only [both, if_false] using pcU
    refine ⟨u, prefixEvents, began, readyU, memU, spU, ?_, fun r h₉ _ => keptU r h₉, ?_, by omega⟩
    · simpa [rttEligible, both] using skip
    · intro eligible
      exact False.elim (both eligible.1)

end Quic.OnAck.ARM64
