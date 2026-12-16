import Proofs.QuicPTOPeriodUncappedARM64Invalid
import Expected.QuicPTOPeriodUncappedARM64Overflow
import Proofs.QuicPTOPeriodUncappedReference

namespace Quic.PTOPeriodUncapped.ARM64
open Arm64

private def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0),
   .addSubImm .W64 .SUBS .xzr (.gpr 1) 2 false,
   .bCond .HI 108,
   .ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 2280),
   .bitfield .W64 .UBFM (.gpr 4) (.gpr 3) 62 63,
   .cbz .W64 true (.gpr 4) 96,
   .bitfield .W64 .UBFM (.gpr 3) (.gpr 3) 62 61,
   .moveWide .W64 .MOVZ (.gpr 4) 1000 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 4) .LSL 0,
   .condSelect .W64 .CSEL (.gpr 3) (.gpr 3) (.gpr 4) .CS,
   .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 2272),
   .addSubShift .W64 .ADDS (.gpr 3) (.gpr 3) (.gpr 4) .LSL 0,
   .bCond .CS 68,
   .addSubImm .W64 .SUBS .xzr (.gpr 1) 2 false,
   .bCond .NE 16,
   .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 2096),
   .addSubShift .W64 .ADDS (.gpr 3) (.gpr 3) (.gpr 4) .LSL 0,
   .bCond .CS 48,
   .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 2296),
   .moveWide .W64 .MOVZ (.gpr 5) 64 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 5) .LSL 0,
   .bCond .CS 32,
   .dataProc2 .W64 .LSLV (.gpr 5) (.gpr 3) (.gpr 4),
   .dataProc2 .W64 .LSRV (.gpr 6) (.gpr 5) (.gpr 4),
   .addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 3) .LSL 0,
   .bCond .NE 16,
   .str .X64 (.gpr 5) (.Offset (.gpr 2) 0),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30),
   .moveWide .W64 .MOVZ (.gpr 0) 2 0,
   .ret (.gpr 30)]

private def inst (i : Fin words.length) : Instr := instructions[i.val]'(by exact i.isLt)

private theorem imageDecodes : words.map decode = instructions.map some := by decide +kernel

private theorem decoded (i : Fin words.length) :
    decode words[i.val] = some (inst i) := by
  have same := congrArg (fun ws : List (Option Instr) => ws[i.val]?) imageDecodes
  simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt), Option.map_some,
    Option.some.injEq] at same
  exact same

private theorem fetchedStep (base : Word) (s u : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base i.val) (ev : observe s (inst i) = event)
    (exec : (program base).evalInst (inst i) s = u)
    (rest : Fetched (program base) u trace t) :
    Fetched (program base) s (event :: trace) t := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have fetch : (program base).fetchMem s.mem s.pc = some (inst i) := by
    rw [pc]
    simp only [addr, program, Program.fetchMem, aligned, executable, word, decoded, Bool.not_true]
    rfl
  rw [← ev]
  rw [← exec] at rest
  exact .next running fetch rest

private def get (s : State) (r : BitVec 5) := s.readReg64 (.gpr r)
private def put (s : State) (r : BitVec 5) (v : Word) := s.writeReg64 (.gpr r) v
private def cmp (a b : Word) := (AddWithCarry64 a (~~~b) true).2
private def atPC (base : Word) (n : Nat) (s : State) := s.setPC (addr base n)

private theorem cmpCarry (a b : Word) : (cmp a b).c = decide (b.toNat ≤ a.toNat) := by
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

private theorem wordLoad (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (get s b + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (put s d (s.mem.read64 (get s b + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, show
      s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true from allowed, State.writeReg, get, put]

private theorem pcAdvance (base : Word) (n : Nat) (s : State) (h : s.pc = addr base n) :
    s.advancePC = atPC base (n + 1) s := by
  simp [State.advancePC, State.setPC, atPC, addr, h, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem branchTo (base : Word) (i j : Nat) (s : State) (h : s.pc = addr base i)
    (d : Word) (hd : BitVec.ofNat 64 (4*i) + d = BitVec.ofNat 64 (4*j)) :
    s.setPC (s.pc + d) = atPC base j s := by
  simp only [atPC, h, addr, BitVec.add_assoc, hd]

private theorem addCarry (a b : Word) :
    (AddWithCarry64 a b false).2.c = decide ((a+b).toNat < a.toNat) := by
  let sum := 0#65 + (b.setWidth 65 + a.setWidth 65)
  have maxA := a.isLt
  have maxB := b.isLt
  have sumNat : sum.toNat = a.toNat + b.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat, BitVec.toNat_add]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem addResult (a b : Word) :
    (AddWithCarry64 a b false).1 = a+b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  simp [BitVec.setWidth_add, BitVec.add_comm]

private theorem wordStore (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (get s b + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write64 (get s b + off) (get s d))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, show
      s.mem.canWrite (s.readReg64 (.gpr b) + off) 8 = true from allowed, get]

private theorem branchCond (base : Word) (idx to : Nat) (delta : Word)
    (s : State) (pc : s.pc = addr base idx)
    (displacement : BitVec.ofNat 64 (4*idx) + delta = BitVec.ofNat 64 (4*to))
    (taken : ConditionHolds cc s.pstate = true) :
    (program base).evalInst (.bCond cc delta) s = atPC base to s := by
  change (if ConditionHolds cc s.pstate then s.setPC (s.pc + delta)
    else s.advancePC) = _
  rw [taken]
  exact branchTo base idx to s pc delta displacement

private theorem branchSkip (base : Word) (idx : Nat) (delta : Word)
    (s : State) (pc : s.pc = addr base idx)
    (untaken : ConditionHolds cc s.pstate = false) :
    (program base).evalInst (.bCond cc delta) s = atPC base (idx+1) s := by
  change (if ConditionHolds cc s.pstate then s.setPC (s.pc + delta)
    else s.advancePC) = _
  rw [untaken]
  exact pcAdvance base idx s pc

private theorem condHI (a b : Word) : ConditionHolds .HI (cmp a b) =
    decide (b.toNat < a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ConditionHolds, cmpCarry, cmpZero, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem condLS (a b : Word) : ConditionHolds .LS (cmp a b) =
    decide (a.toNat ≤ b.toNat) := by
  change (!(ConditionHolds .HI (cmp a b))) = _
  rw [condHI]
  by_cases h : b.toNat < a.toNat
  · simp [h, show ¬ a.toNat ≤ b.toNat by omega]
  · simp [h, show a.toNat ≤ b.toNat by omega]

private theorem condNE (a b : Word) : ConditionHolds .NE (cmp a b) = decide (a ≠ b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ConditionHolds, cmpZero, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  rw [BitVec.toNat_inj]

private theorem leftShiftVar (x : Word) (y : Nat) (h : y < 64) :
    shift64 x .LSL (BitVec.ofNat 64 y).toNat = x <<< y := by
  simp [shift64, BitVec.toNat_ofNat, show y % 2^64 = y by omega, show y % 64 = y by omega]

private theorem rightShiftVar (x : Word) (y : Nat) (h : y < 64) :
    shift64 x .LSR (BitVec.ofNat 64 y).toNat = x >>> y := by
  simp [shift64, BitVec.toNat_ofNat, show y % 2^64 = y by omega, show y % 64 = y by omega]

private theorem joinTrace {p : Program} {s t u : State} {a b : List Event}
    (first : Fetched p s a t) (rest : Fetched p t b u) :
    Fetched p s (a ++ b) u := by
  induction first with
  | done => exact rest
  | next live fetch _ ih => exact .next live fetch (ih rest)

private theorem carryTrue (a b : Word) :
    ConditionHolds .CS (AddWithCarry64 a b false).2 = decide ((a+b).toNat < a.toNat) :=
  addCarry a b

private theorem readAtReg (s : State) (a : Word) (d b : BitVec 5) (off : Word)
    (base : Word) (i : Nat)
    (pc : s.pc = addr base i) (r : get s b + off = a) (allowed : s.mem.canRead a 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      atPC base (i+1) (put s d (s.mem.read64 a)) := by
  rw [wordLoad base s d b off (r.symm ▸ allowed), pcAdvance base i (put s d (s.mem.read64 (get s b + off))) pc, r]

private theorem fetchedBeforeFirstAdd (base : Word) (s : State) (e : Entry base s)
    (valid : (inputs s).space.toNat ≤ 2) (varFits : (inputs s).variance >>> (62 : Nat) = 0) :
    ∃ q, Fetched (program base) s
      [(addr base 0, some (ptr s 1, 8), none), eventAt base 1, eventAt base 2,
       (addr base 3, some (ptr s 0 + varianceOffset, 8), none),
       eventAt base 4, eventAt base 5, eventAt base 6, eventAt base 7, eventAt base 8,
       eventAt base 9, (addr base 10, some (ptr s 0 + smoothOffset, 8), none)] q ∧
      q.pc = addr base 11 ∧ q.mem = s.mem ∧ q.status = .Running ∧
      get q 0 = ptr s 0 ∧ get q 1 = (inputs s).space ∧ get q 2 = ptr s 2 ∧
      get q 3 = basePeriod (inputs s).variance ∧ get q 4 = (inputs s).smooth ∧
      (∀ r : BitVec 5, 7 ≤ r.toNat → ptr q r = ptr s r) ∧ platform q = platform s := by
  let w := inputs s
  let four := w.variance <<< (2 : Nat)
  let q1 := atPC base 1 (put s 1 w.space)
  let q2 := atPC base 2 (q1.setPState (cmp w.space 2))
  let q3 := atPC base 3 q2
  let q4 := atPC base 4 (put q3 3 w.variance)
  let q5 := atPC base 5 (put q4 4 (w.variance >>> (62 : Nat)))
  let q6 := atPC base 6 q5
  let q7 := atPC base 7 (put q6 3 four)
  let q8 := atPC base 8 (put q7 4 1000)
  let q9 := atPC base 9 (q8.setPState (cmp four 1000))
  let q10 := atPC base 10 (put q9 3 (basePeriod w.variance))
  let q11 := atPC base 11 (put q10 4 w.smooth)
  refine ⟨q11, ?_, rfl, rfl, e.running, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · apply fetchedStep base s q1 ⟨0, by decide⟩ e.image e.running
    · simpa [addr] using e.pc
    · change (s.pc, some (ptr s 1 + 0, 8), none) = _
      simp [e.pc, addr]
    · exact readAtReg s (ptr s 1) 1 1 0 base 0 (by simpa [addr] using e.pc)
        (show ptr s 1 + 0#64 = ptr s 1 by simp) e.readSpace
    apply fetchedStep base q1 q2 ⟨1, by decide⟩ e.image e.running rfl rfl
    · change (q1.setPState (cmp w.space 2)).advancePC = _
      rw [pcAdvance base 1 _ rfl]
    apply fetchedStep base q2 q3 ⟨2, by decide⟩ e.image e.running rfl rfl
    · apply branchSkip base 2 108 q2 rfl
      change ConditionHolds .HI (cmp w.space 2) = false
      rw [condHI]
      exact decide_eq_false (by change ¬ 2 < (inputs s).space.toNat; omega)
    apply fetchedStep base q3 q4 ⟨3, by decide⟩ e.image e.running rfl rfl
    · exact readAtReg q3 (ptr s 0 + varianceOffset) 3 0 2280 base 3 rfl rfl e.readVariance
    apply fetchedStep base q4 q5 ⟨4, by decide⟩ e.image e.running rfl rfl
    · change (put q4 4 (w.variance >>> (62 : Nat))).advancePC = _
      rw [pcAdvance base 4 _ rfl]
    apply fetchedStep base q5 q6 ⟨5, by decide⟩ e.image e.running rfl rfl
    · change (if ((w.variance >>> (62 : Nat)) == 0#64) != true then
        q5.setPC (q5.pc + 96) else q5.advancePC) = _
      have var0 : w.variance >>> (62 : Nat) = 0#64 := varFits
      simp only [var0, show ((0#64 == 0#64) != true) = false from rfl, Bool.false_eq_true, if_false]
      rw [pcAdvance base 5 _ rfl]
    apply fetchedStep base q6 q7 ⟨6, by decide⟩ e.image e.running rfl rfl
    · change (put q6 3 four).advancePC = _
      rw [pcAdvance base 6 _ rfl]
    apply fetchedStep base q7 q8 ⟨7, by decide⟩ e.image e.running rfl rfl
    · change (put q7 4 1000).advancePC = _
      rw [pcAdvance base 7 _ rfl]
    apply fetchedStep base q8 q9 ⟨8, by decide⟩ e.image e.running rfl rfl
    · change (q8.setPState (cmp four 1000)).advancePC = _
      rw [pcAdvance base 8 _ rfl]
    apply fetchedStep base q9 q10 ⟨9, by decide⟩ e.image e.running rfl rfl
    · change (put q9 3 (if (cmp four 1000).c then four else 1000)).advancePC = _
      rw [cmpCarry, pcAdvance base 9 _ rfl]
      change atPC base 10 (put q9 3 (if decide (1000 ≤ four.toNat) then four else 1000)) = _
      simp only [decide_eq_true_eq]
      change atPC base 10 (put q9 3 (if 1000 ≤ four.toNat then four else 1000)) =
        atPC base 10 (put q9 3 (if four.toNat < 1000 then 1000 else four))
      by_cases h : four.toNat < 1000
      · simp only [if_neg (show ¬ 1000 ≤ four.toNat by omega), if_pos h]
      · simp only [if_pos (show 1000 ≤ four.toNat by omega), if_neg h]
    apply fetchedStep base q10 q11 ⟨10, by decide⟩ e.image e.running rfl rfl
    · exact readAtReg q10 (ptr s 0 + smoothOffset) 4 0 2272 base 10 rfl rfl e.readSmooth
    exact .done q11
  · intro r hr
    have h1 : r ≠ 1#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (1#5).toNat) hr
    have h3 : r ≠ 3#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (3#5).toNat) hr
    have h4 : r ≠ 4#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (4#5).toNat) hr
    simp [q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, ptr, atPC, put, State.setPC,
      State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, h1, h3, h4]

private theorem stableCell (m : Memory) (p a value : Word)
    (apart : ∀ i, i < 8 → a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p value).cells a = m.cells a := by
  have h0 := apart 0 (by decide)
  have h1 := apart 1 (by decide)
  have h2 := apart 2 (by decide)
  have h3 := apart 3 (by decide)
  have h4 := apart 4 (by decide)
  have h5 := apart 5 (by decide)
  have h6 := apart 6 (by decide)
  have h7 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7, if_false]

private theorem stableAll {m n : Memory} (a : Word) (width : Nat)
    (cells : ∀ i, i < width → m.cells (a + BitVec.ofNat 64 i) = n.cells (a + BitVec.ofNat 64 i)) :
    (∀ p, m.allPerm p a width = n.allPerm p a width) ∧
    m.allNoLazyFree a width = n.allNoLazyFree a width := by
  induction width generalizing a with
  | zero => simp [Memory.allPerm, Memory.allNoLazyFree]
  | succ width ih =>
    have head := cells 0 (by omega)
    change m.cells (a + 0#64) = n.cells (a + 0#64) at head
    simp only [BitVec.add_zero] at head
    have tail : ∀ i, i < width → m.cells (a + 1#64 + BitVec.ofNat 64 i) =
        n.cells (a + 1#64 + BitVec.ofNat 64 i) := by
      intro i hi
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using cells (1 + i) (by omega)
    have ⟨perm, lazy⟩ := ih (a + 1#64) tail
    simp only [Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree, head, perm, lazy,
      and_self, implies_true]

private theorem stableImage (base p : Word) (m : Memory) (value : Word) (loaded : HasImage base m)
    (separate : apart base (4 * words.length) p 8) : HasImage base (m.write64 p value) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := addr base i.val
  have cells (j : Nat) (hj : j < 4) : (m.write64 p value).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a addr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 31 := i.isLt
    exact separate (4 * i.val + j) (by change _ < 124; omega) k hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 p value).canExec a 4 = true ∧ (m.write64 p value).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

private theorem preservedPut (t : State) (r : BitVec 5) (v : Word) (k : BitVec 5) (h : k ≠ r) :
    get (put t r v) k = get t k := by
  by_cases writeZero : r = 31#5
  · subst r
    rfl
  · simp [put, get, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, h, writeZero]

private theorem putRead (t : State) (r : BitVec 5) (v : Word) (valid : r ≠ 31#5) :
    get (put t r v) r = v := by
  simp [get, put, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, valid]

private theorem pcRead (base : Word) (i : Nat) (s : State) (r : BitVec 5) :
    get (atPC base i s) r = get s r := rfl

private theorem addWithFlags (base : Word) (s : State) (i : Nat) (a b : Word)
    (pc : s.pc = addr base i) (arg1 : get s 3 = a) (arg2 : get s 4 = b) :
    (program base).evalInst (.addSubShift .W64 .ADDS (.gpr 3) (.gpr 3) (.gpr 4) .LSL 0) s =
      atPC base (i+1) ((put s 3 (a+b)).setPState (AddWithCarry64 a b false).2) := by
  have eval : (program base).evalInst (.addSubShift .W64 .ADDS (.gpr 3) (.gpr 3) (.gpr 4) .LSL 0) s =
      ((put s 3 ((AddWithCarry64 (get s 3) (get s 4) false).1)).setPState
        (AddWithCarry64 (get s 3) (get s 4) false).2).advancePC := by
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      get, put, State.readReg, State.writeReg]
  rw [eval, arg1, arg2, addResult]
  exact pcAdvance base i ((put s 3 (a+b)).setPState (AddWithCarry64 a b false).2) pc

private theorem cmpSpaceStep (base : Word) (s : State) (i : Nat) (v : Word)
    (pc : s.pc = addr base i) (r : get s 1 = v) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr (.gpr 1) 2 false) s =
      atPC base (i+1) (s.setPState (cmp v 2)) := by
  change (s.setPState (cmp (get s 1) 2)).advancePC = _
  rw [r]
  exact pcAdvance base i (s.setPState (cmp v 2)) pc

private theorem cmpStep (base : Word) (s : State) (i : Nat) (r1 r2 : BitVec 5) (a b : Word)
    (pc : s.pc = addr base i) (arg1 : get s r1 = a) (arg2 : get s r2 = b) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr r1) (.gpr r2) .LSL 0) s =
      atPC base (i+1) (s.setPState (cmp a b)) := by
  have eq : (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr r1) (.gpr r2) .LSL 0) s =
      (s.setPState (cmp (get s r1) (get s r2))).advancePC := by
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      get, cmp, State.readReg, State.writeReg, State.writeReg64]
  rw [eq, arg1, arg2]
  exact pcAdvance base i (s.setPState (cmp a b)) pc

private def smoothSum (s : State) : Word := basePeriod (inputs s).variance + (inputs s).smooth
private def adjustedSum (s : State) : Word :=
  smoothSum s + if (inputs s).space = 2 then (inputs s).delay else 0

private theorem fetchedToBackoff (base : Word) (s q : State) (e : Entry base s)
    (pc : q.pc = addr base 11) (mem : q.mem = s.mem) (live : q.status = .Running)
    (conn : get q 0 = ptr s 0) (space : get q 1 = (inputs s).space) (out : get q 2 = ptr s 2)
    (variance : get q 3 = basePeriod (inputs s).variance) (smooth : get q 4 = (inputs s).smooth)
    (regs : ∀ r : BitVec 5, 7 ≤ r.toNat → ptr q r = ptr s r) (amb : platform q = platform s)
    (smoothFits : ¬ (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat)
    (delayFits : ¬ (adjustedSum s).toNat < (smoothSum s).toNat) :
    ∃ t, Fetched (program base) q (routeTrace base s) t ∧
      t.pc = addr base 18 ∧ t.mem = s.mem ∧ t.status = .Running ∧
      get t 0 = ptr s 0 ∧ get t 2 = ptr s 2 ∧ get t 3 = adjustedSum s ∧
      (∀ r : BitVec 5, 7 ≤ r.toNat → ptr t r = ptr s r) ∧ platform t = platform s := by
  let w := inputs s
  let sum := smoothSum s
  let q12 := atPC base 12 ((put q 3 sum).setPState (AddWithCarry64 (basePeriod w.variance) w.smooth false).2)
  let q13 := atPC base 13 q12
  let q14 := atPC base 14 (q13.setPState (cmp w.space 2))
  have im : HasImage base q.mem := mem ▸ e.image
  have continuation {trace : List Event} {t : State} (tail : Fetched (program base) q14 trace t) :
      Fetched (program base) q (eventAt base 11 :: eventAt base 12 :: eventAt base 13 :: trace) t := by
    apply fetchedStep base q q12 ⟨11, by decide⟩ im live pc
    · simp [observe, inst, instructions, eventAt, pc]
    · exact addWithFlags base q 11 _ _ pc variance smooth
    apply fetchedStep base q12 q13 ⟨12, by decide⟩ im live rfl rfl
    · apply branchSkip base 12 68 q12 rfl
      change ConditionHolds .CS (AddWithCarry64 (basePeriod w.variance) w.smooth false).2 = false
      rw [carryTrue]
      exact decide_eq_false smoothFits
    apply fetchedStep base q13 q14 ⟨13, by decide⟩ im live rfl rfl
    · exact cmpSpaceStep base q13 13 w.space rfl
        (by change get (put q 3 sum) 1 = w.space; rw [preservedPut _ _ _ _ (by decide)]; exact space)
    exact tail
  have q14get (r : BitVec 5) (h : r ≠ 3#5) : get q14 r = get q r := by
    change get (put q 3 sum) r = _
    exact preservedPut q 3 sum r h
  have q14first : get q14 0 = ptr s 0 := (q14get 0 (by decide)).trans conn
  have q14out : get q14 2 = ptr s 2 := (q14get 2 (by decide)).trans out
  have q14sum : get q14 3 = sum := putRead _ _ _ (by decide)
  have q14regs (r : BitVec 5) (hr : 7 ≤ r.toNat) : ptr q14 r = ptr s r := by
    have hn : r ≠ 3#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (3#5).toNat) hr
    exact (q14get r hn).trans (regs r hr)
  by_cases app : w.space = 2
  · let q15 := atPC base 15 q14
    let q16 := atPC base 16 (put q15 4 w.delay)
    let q17 := atPC base 17 ((put q16 3 (sum+w.delay)).setPState (AddWithCarry64 sum w.delay false).2)
    let q18 := atPC base 18 q17
    have sumEq : adjustedSum s = sum+w.delay := by
      change sum + (if w.space = 2 then w.delay else 0) = _
      rw [if_pos app]
    refine ⟨q18, ?_, rfl, mem, live, ?_, ?_, ?_, ?_, amb⟩
    · unfold routeTrace
      have app' : (inputs s).space = 2 := app
      rw [if_pos app']
      apply continuation
      apply fetchedStep base q14 q15 ⟨14, by decide⟩ im live rfl rfl
      · apply branchSkip base 14 16 q14 rfl
        change ConditionHolds .NE (cmp w.space 2) = false
        simp only [condNE, app]
        rfl
      apply fetchedStep base q15 q16 ⟨15, by decide⟩ im live rfl
      · change (addr base 15, some (get q15 0 + delayOffset, 8), none) = _
        rw [show get q15 0 = ptr s 0 from q14first]
      · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 2096)) q15 = _
        rw [readAtReg q15 (ptr s 0 + delayOffset) 4 0 2096 base 15 rfl
          (by change get q14 0 + delayOffset = _; rw [q14first]) (mem.symm ▸ e.readDelay),
          show q15.mem = s.mem from mem]
        rfl
      apply fetchedStep base q16 q17 ⟨16, by decide⟩ im live rfl rfl
      · exact addWithFlags base q16 16 sum w.delay rfl
          (by change get (put q15 4 w.delay) 3 = _; rw [preservedPut _ _ _ _ (by decide)]; exact q14sum)
          (by change get (put q15 4 w.delay) 4 = w.delay; exact putRead _ _ _ (by decide))
      apply fetchedStep base q17 q18 ⟨17, by decide⟩ im live rfl rfl
      · apply branchSkip base 17 48 q17 rfl
        change ConditionHolds .CS (AddWithCarry64 sum w.delay false).2 = false
        rw [carryTrue]
        exact decide_eq_false (sumEq ▸ delayFits)
      exact .done q18
    · change get (put (put q15 4 w.delay) 3 (sum+w.delay)) 0 = _
      rw [preservedPut _ _ _ _ (by decide), preservedPut _ _ _ _ (by decide)]
      exact q14first
    · change get (put (put q15 4 w.delay) 3 (sum+w.delay)) 2 = _
      rw [preservedPut _ _ _ _ (by decide), preservedPut _ _ _ _ (by decide)]
      exact q14out
    · rw [sumEq]
      exact putRead _ _ _ (by decide)
    · intro r hr
      have h3 : r ≠ 3#5 := by intro he; subst r; exact (by decide : ¬ 7 ≤ (3#5).toNat) hr
      have h4 : r ≠ 4#5 := by intro he; subst r; exact (by decide : ¬ 7 ≤ (4#5).toNat) hr
      change get (put (put q15 4#5 w.delay) 3#5 (sum+w.delay)) r = _
      rw [preservedPut _ _ _ _ h3, preservedPut _ _ _ _ h4]
      exact q14regs r hr
  · let q18 := atPC base 18 q14
    refine ⟨q18, ?_, rfl, mem, live, q14first, q14out, ?_, q14regs, amb⟩
    · unfold routeTrace
      have app' : (inputs s).space ≠ 2 := app
      rw [if_neg app']
      apply continuation
      apply fetchedStep base q14 q18 ⟨14, by decide⟩ im live rfl rfl
      · apply branchCond base 14 18 16 q14 rfl (by decide)
        change ConditionHolds .NE (cmp w.space 2) = true
        rw [condNE]
        exact decide_eq_true app
      exact .done q18
    · change get q14 3 = sum + (if w.space = 2 then w.delay else 0)
      rw [if_neg app]
      change get q14 3 = sum + 0#64
      rw [BitVec.add_zero]
      exact q14sum

private def outputPeriod (s : State) : Word := adjustedSum s <<< backoff (inputs s).count

set_option maxHeartbeats 1000000 in
private theorem fetchedFinish (base : Word) (s q : State) (e : Entry base s)
    (pc : q.pc = addr base 18) (mem : q.mem = s.mem) (live : q.status = .Running)
    (conn : get q 0 = ptr s 0) (out : get q 2 = ptr s 2)
    (sum : get q 3 = adjustedSum s)
    (regs : ∀ r : BitVec 5, 7 ≤ r.toNat → ptr q r = ptr s r) (amb : platform q = platform s)
    (cap : backoff (inputs s).count < 64)
    (shiftFits : outputPeriod s >>> backoff (inputs s).count = adjustedSum s)
    (ref : result (inputs s) = (0, some (outputPeriod s))) :
    ∃ t, Fetched (program base) q
      ((addr base 18, some (ptr s 0 + countOffset, 8), none) ::
       ([19, 20, 21, 22, 23, 24, 25].map (eventAt base)) ++
       [(addr base 26, none, some (ptr s 2, 8)), eventAt base 27, eventAt base 28]) t ∧
      t.mem = referenceMemory s ∧ PlatformReturn s t := by
  let value := (inputs s).count
  let n := backoff value
  let total := adjustedSum s
  let period := outputPeriod s
  let q19 := atPC base 19 (put q 4 value)
  let q20 := atPC base 20 (put q19 5 64)
  let q21 := atPC base 21 (q20.setPState (cmp value 64))
  let q22 := atPC base 22 q21
  let q23 := atPC base 23 (put q22 5 period)
  let q24 := atPC base 24 (put q23 6 (period >>> n))
  let q25 := atPC base 25 (q24.setPState (cmp (period >>> n) total))
  let q26 := atPC base 26 q25
  let stored := s.mem.write64 (ptr s 2) period
  let q27 := atPC base 27 (q26.setMem stored)
  let q28 := atPC base 28 (put q27 0 0)
  let t := q28.setPC (ptr s 30)
  have im : HasImage base q.mem := mem ▸ e.image
  have im27 : HasImage base stored := stableImage base (ptr s 2) s.mem period e.image e.codeOutput
  have eq3 (u : State) (r : BitVec 5) (v : Word) (h : get u 3 = total) (ne : 3#5 ≠ r) :
      get (put u r v) 3 = total := (preservedPut u r v 3 ne).trans h
  have t3 : get q24 3 = total := by
    change get (put q23 6#5 (period >>> n)) 3 = total
    apply eq3 _ _ _ _ (by decide)
    change get (put q22 5#5 period) 3 = total
    apply eq3 _ _ _ _ (by decide)
    change get (put (put q 4#5 value) 5#5 64) 3 = total
    rw [preservedPut _ _ _ _ (by decide), preservedPut _ _ _ _ (by decide)]
    exact sum
  have retained (r : BitVec 5) (h4 : r ≠ 4#5) (h5 : r ≠ 5#5) (h6 : r ≠ 6#5) :
      get q26 r = get q r := by
    change get (put (put (put (put q 4#5 value) 5#5 64) 5#5 period) 6#5 (period >>> n)) r = _
    rw [preservedPut _ _ _ _ h6, preservedPut _ _ _ _ h5,
      preservedPut _ _ _ _ h5, preservedPut _ _ _ _ h4]
  have atReturn : get q28 30 = ptr s 30 := by
    change get (put q27 0#5 0) 30 = _
    rw [preservedPut _ _ _ _ (by decide)]
    exact (retained 30 (by decide) (by decide) (by decide)).trans (regs 30 (by decide))
  refine ⟨t, ?_, ?_, ?_⟩
  · apply fetchedStep base q q19 ⟨18, by decide⟩ im live pc
    · change (q.pc, some (get q 0 + countOffset, 8), none) = _
      rw [conn, pc]
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 2296)) q = _
      rw [readAtReg q (ptr s 0 + countOffset) 4 0 2296 base 18 pc
        (by change get q 0 + countOffset = _; rw [conn]) (mem.symm ▸ e.readCount), mem]
      rfl
    apply fetchedStep base q19 q20 ⟨19, by decide⟩ im live rfl rfl
    · change (put q19 5 64).advancePC = _
      rw [pcAdvance base 19 _ rfl]
    apply fetchedStep base q20 q21 ⟨20, by decide⟩ im live rfl rfl
    · exact cmpStep base q20 20 4 5 value 64 rfl
        (by change get (put q19 5#5 64) 4#5 = _; rw [preservedPut _ _ _ _ (by decide)]; exact putRead _ _ _ (by decide))
        (putRead _ _ _ (by decide))
    apply fetchedStep base q21 q22 ⟨21, by decide⟩ im live rfl rfl
    · apply branchSkip base 21 32 q21 rfl
      change (cmp value 64).c = false
      rw [cmpCarry]
      exact decide_eq_false (Nat.not_le.mpr cap)
    apply fetchedStep base q22 q23 ⟨22, by decide⟩ im live rfl rfl
    · change (put q22 5 (shift64 (get q22 3) .LSL (get q22 4).toNat)).advancePC = _
      have r3 : get q22 3 = total := by
        change get (put (put q 4#5 value) 5#5 64) 3 = total
        rw [preservedPut _ _ _ _ (by decide), preservedPut _ _ _ _ (by decide)]
        exact sum
      have r4 : get q22 4 = BitVec.ofNat 64 n := by
        change get (put q19 5#5 64) 4#5 = BitVec.ofNat 64 value.toNat
        rw [preservedPut _ _ _ _ (by decide), BitVec.ofNat_toNat]
        exact putRead _ _ _ (by decide)
      rw [r3, r4, leftShiftVar total n cap, pcAdvance base 22 _ rfl]
      rfl
    apply fetchedStep base q23 q24 ⟨23, by decide⟩ im live rfl rfl
    · change (put q23 6 (shift64 (get q23 5) .LSR (get q23 4).toNat)).advancePC = _
      have r5 : get q23 5 = period := putRead _ _ _ (by decide)
      have r4 : get q23 4 = BitVec.ofNat 64 n := by
        change get (put q22 5#5 period) 4#5 = _
        rw [preservedPut _ _ _ _ (by decide)]
        change get (put q19 5#5 64) 4#5 = BitVec.ofNat 64 value.toNat
        rw [preservedPut _ _ _ _ (by decide), BitVec.ofNat_toNat]
        exact putRead _ _ _ (by decide)
      rw [r5, r4, rightShiftVar period n cap, pcAdvance base 23 _ rfl]
    apply fetchedStep base q24 q25 ⟨24, by decide⟩ im live rfl rfl
    · exact cmpStep base q24 24 6 3 (period >>> n) total rfl (putRead _ _ _ (by decide)) t3
    apply fetchedStep base q25 q26 ⟨25, by decide⟩ im live rfl rfl
    · apply branchSkip base 25 16 q25 rfl
      change ConditionHolds .NE (cmp (period >>> n) total) = false
      rw [condNE, show period >>> n = total from shiftFits]
      exact decide_eq_false (not_not_intro rfl)
    have outPointer : get q26 2 = ptr s 2 :=
      (retained 2 (by decide) (by decide) (by decide)).trans out
    apply fetchedStep base q26 q27 ⟨26, by decide⟩ im live rfl
    · change (addr base 26, none, some (get q26 2 + 0#64, 8)) = _
      rw [outPointer, BitVec.add_zero]
    · change (program base).evalInst (.str .X64 (.gpr 5) (.Offset (.gpr 2) 0)) q26 = _
      rw [wordStore base q26 5 2 0 (by
          change q.mem.canWrite (get q26 2 + 0#64) 8 = true
          rw [outPointer, mem, BitVec.add_zero]
          exact e.writeOutput)]
      have val5 : get q26 5 = period := by
        change get (put q23 6#5 (period >>> n)) 5#5 = _
        rw [preservedPut _ _ _ _ (by decide)]
        exact putRead _ _ _ (by decide)
      change (q26.setMem (q.mem.write64 (get q26 2 + 0#64) (get q26 5))).advancePC = _
      rw [outPointer, BitVec.add_zero, mem, val5, pcAdvance base 26 _ rfl]
    apply fetchedStep base q27 q28 ⟨27, by decide⟩ im27 live rfl rfl
    · change (put q27 0 0).advancePC = _
      rw [pcAdvance base 27 _ rfl]
    apply fetchedStep base q28 t ⟨28, by decide⟩ im27 live rfl rfl
    · change q28.setPC (get q28 30) = _
      rw [atReturn]
    exact .done t
  · simp only [referenceMemory, ref]
    rfl
  · refine ⟨rfl, ?_, live, ?_, ?_, amb⟩
    · change (ambient q).sp = (ambient s).sp
      exact congrArg State.sp (congrArg Prod.fst amb)
    · rw [ref]
      rfl
    · intro r hr
      have h0 : r ≠ 0#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (0#5).toNat) hr
      have h4 : r ≠ 4#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (4#5).toNat) hr
      have h5 : r ≠ 5#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (5#5).toNat) hr
      have h6 : r ≠ 6#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (6#5).toNat) hr
      change get (put q27 0#5 0) r = _
      rw [preservedPut _ _ _ _ h0]
      exact (retained r h4 h5 h6).trans (regs r hr)

private theorem successFits (s : State) (v : Word) (ref : result (inputs s) = (0, some v)) :
    (inputs s).space.toNat ≤ 2 ∧ (inputs s).variance >>> (62 : Nat) = 0 ∧
    ¬ (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat ∧
    ¬ (adjustedSum s).toNat < (smoothSum s).toNat ∧
    backoff (inputs s).count < 64 ∧
    outputPeriod s >>> backoff (inputs s).count = adjustedSum s ∧ v = outputPeriod s := by
  rw [← checkedPeriod_eq] at ref
  change (if 2 < (inputs s).space.toNat ∨ (inputs s).variance >>> (62 : Nat) ≠ 0 then
      (2, none) else if (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat ∨
        (adjustedSum s).toNat < (smoothSum s).toNat ∨
        64 ≤ backoff (inputs s).count ∨ outputPeriod s >>> backoff (inputs s).count ≠ adjustedSum s then (2, none)
      else (0, some (outputPeriod s))) = (0, some v) at ref
  split at ref
  · cases ref
  · rename_i valid
    split at ref
    · cases ref
    · rename_i fits
      simp only [not_or, Decidable.not_not] at valid fits
      refine ⟨by omega, valid.2, fits.1, fits.2.1, Nat.lt_of_not_ge fits.2.2.1, fits.2.2.2, ?_⟩
      exact (Option.some.inj (congrArg Prod.snd ref)).symm

theorem success_platform :
  ∀ base s, Entry base s → ∀ v, result (inputs s) = (0, some v) →
    ∃ t, Fetched (program base) s (successTrace base s) t ∧
      t.mem = referenceMemory s ∧ PlatformReturn s t ∧ (successTrace base s).length ≤ 29 := by
  intro base s e v ref
  obtain ⟨valid, varFit, smoothFit, delayFit, countFit, shiftFit, hv⟩ := successFits s v ref
  obtain ⟨q, start, pc, mem, live, conn, space, out, var, smooth, regs, amb⟩ :=
    fetchedBeforeFirstAdd base s e valid varFit
  obtain ⟨u, middle, pc', mem', live', conn', out', sum, regs', amb'⟩ :=
    fetchedToBackoff base s q e pc mem live conn space out var smooth regs amb smoothFit delayFit
  obtain ⟨t, finish, memory, ret⟩ :=
    fetchedFinish base s u e pc' mem' live' conn' out' sum regs' amb' countFit shiftFit (hv ▸ ref)
  refine ⟨t, ?_, memory, ret, ?_⟩
  · simpa only [successTrace, List.append_assoc] using joinTrace start (joinTrace middle finish)
  ·
    unfold successTrace routeTrace
    by_cases app : (inputs s).space = 2#64
    · simp [app]
    · simp [app]

theorem success_equal : ExpectedSuccess := by
  intro base s e v ref
  obtain ⟨t,run,mem,done,bound⟩ := success_platform base s e v ref
  exact ⟨t,run,mem,done.normal,bound⟩

#print axioms success_equal

private theorem finishFailure (base : Word) (s q : State) (e : Entry base s)
    (pc : q.pc = addr base 29) (mem : q.mem = s.mem) (live : q.status = .Running)
    (regs : ∀ r : BitVec 5, 7 ≤ r.toNat → ptr q r = ptr s r) (amb : platform q = platform s)
    (ref : result (inputs s) = (2, none)) :
    ∃ t, Fetched (program base) q [eventAt base 29, eventAt base 30] t ∧
      t.mem = referenceMemory s ∧ PlatformReturn s t := by
  let q30 := atPC base 30 (put q 0 2)
  let t := q30.setPC (ptr s 30)
  have im : HasImage base q.mem := mem ▸ e.image
  refine ⟨t, ?_, ?_, ?_⟩
  · apply fetchedStep base q q30 ⟨29, by decide⟩ im live pc
    · simp [observe, inst, instructions, eventAt, pc]
    · change (put q 0 2).advancePC = _
      rw [pcAdvance base 29 (put q 0 2) pc]
    apply fetchedStep base q30 t ⟨30, by decide⟩ im live rfl rfl
    · change q30.setPC (get q30 30) = _
      have h : get q30 30 = ptr s 30 := (preservedPut q 0 2 30 (by decide)).trans (regs 30 (by decide))
      rw [h]
    exact .done t
  · simp only [referenceMemory, ref]
    exact mem
  · refine ⟨rfl, ?_, live, ?_, ?_, amb⟩
    · change (ambient q).sp = (ambient s).sp
      exact congrArg State.sp (congrArg Prod.fst amb)
    · rw [ref]
      rfl
    · intro r hr
      have h0 : r ≠ 0#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (0#5).toNat) hr
      exact (preservedPut q 0 2 r h0).trans (regs r hr)

private theorem rejectsSmooth (base : Word) (s q : State) (e : Entry base s)
    (pc : q.pc = addr base 11) (mem : q.mem = s.mem) (live : q.status = .Running)
    (variance : get q 3 = basePeriod (inputs s).variance) (smooth : get q 4 = (inputs s).smooth)
    (regs : ∀ r : BitVec 5, 7 ≤ r.toNat → ptr q r = ptr s r) (amb : platform q = platform s)
    (smoothOverflow : (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat)
    (ref : result (inputs s) = (2, none)) :
    ∃ t, Fetched (program base) q
      [eventAt base 11, eventAt base 12, eventAt base 29, eventAt base 30] t ∧
      t.mem = referenceMemory s ∧ PlatformReturn s t := by
  let w := inputs s
  let sum := smoothSum s
  let q12 := atPC base 12 ((put q 3 sum).setPState (AddWithCarry64 (basePeriod w.variance) w.smooth false).2)
  let q29 := atPC base 29 q12
  have im : HasImage base q.mem := mem ▸ e.image
  have saved (r : BitVec 5) (hr : 7 ≤ r.toNat) : ptr q29 r = ptr s r := by
    have h3 : r ≠ 3#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (3#5).toNat) hr
    exact (preservedPut q 3 sum r h3).trans (regs r hr)
  obtain ⟨t, tail, memory, ret⟩ := finishFailure base s q29 e rfl mem live saved amb ref
  refine ⟨t, ?_, memory, ret⟩
  apply fetchedStep base q q12 ⟨11, by decide⟩ im live pc
  · simp [observe, inst, instructions, eventAt, pc]
  · exact addWithFlags base q 11 _ _ pc variance smooth
  apply fetchedStep base q12 q29 ⟨12, by decide⟩ im live rfl rfl
  · apply branchCond base 12 29 68 q12 rfl (by decide)
    change ConditionHolds .CS (AddWithCarry64 (basePeriod w.variance) w.smooth false).2 = true
    rw [carryTrue]
    exact decide_eq_true smoothOverflow
  exact tail

private theorem rejectsVariance (base : Word) (s : State) (e : Entry base s)
    (valid : (inputs s).space.toNat ≤ 2) (varOverflow : (inputs s).variance >>> (62 : Nat) ≠ 0)
    (ref : result (inputs s) = (2, none)) :
    ∃ t, Fetched (program base) s
      [(addr base 0, some (ptr s 1, 8), none), eventAt base 1, eventAt base 2,
       (addr base 3, some (ptr s 0 + varianceOffset, 8), none), eventAt base 4, eventAt base 5,
       eventAt base 29, eventAt base 30] t ∧ t.mem = referenceMemory s ∧ PlatformReturn s t := by
  let w := inputs s
  let q1 := atPC base 1 (put s 1 w.space)
  let q2 := atPC base 2 (q1.setPState (cmp w.space 2))
  let q3 := atPC base 3 q2
  let q4 := atPC base 4 (put q3 3 w.variance)
  let q5 := atPC base 5 (put q4 4 (w.variance >>> (62 : Nat)))
  let q29 := atPC base 29 q5
  have saved (r : BitVec 5) (hr : 7 ≤ r.toNat) : ptr q29 r = ptr s r := by
    have h1 : r ≠ 1#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (1#5).toNat) hr
    have h3 : r ≠ 3#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (3#5).toNat) hr
    have h4 : r ≠ 4#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (4#5).toNat) hr
    change get (put (put (put s 1#5 w.space) 3#5 w.variance) 4#5 (w.variance >>> (62 : Nat))) r = _
    rw [preservedPut _ _ _ _ h4, preservedPut _ _ _ _ h3, preservedPut _ _ _ _ h1]
    rfl
  obtain ⟨t, tail, memory, ret⟩ :=
    finishFailure base s q29 e rfl rfl e.running saved rfl ref
  refine ⟨t, ?_, memory, ret⟩
  apply fetchedStep base s q1 ⟨0, by decide⟩ e.image e.running
  · simpa [addr] using e.pc
  · change (s.pc, some (ptr s 1 + 0, 8), none) = _
    simp [e.pc, addr]
  · exact readAtReg s (ptr s 1) 1 1 0 base 0 (by simpa [addr] using e.pc)
      (show ptr s 1 + 0#64 = ptr s 1 by simp) e.readSpace
  apply fetchedStep base q1 q2 ⟨1, by decide⟩ e.image e.running rfl rfl
  · change (q1.setPState (cmp w.space 2)).advancePC = _
    rw [pcAdvance base 1 _ rfl]
  apply fetchedStep base q2 q3 ⟨2, by decide⟩ e.image e.running rfl rfl
  · apply branchSkip base 2 108 q2 rfl
    change ConditionHolds .HI (cmp w.space 2) = false
    rw [condHI]
    exact decide_eq_false (by change ¬ 2 < (inputs s).space.toNat; omega)
  apply fetchedStep base q3 q4 ⟨3, by decide⟩ e.image e.running rfl rfl
  · exact readAtReg q3 (ptr s 0 + varianceOffset) 3 0 2280 base 3 rfl rfl e.readVariance
  apply fetchedStep base q4 q5 ⟨4, by decide⟩ e.image e.running rfl rfl
  · change (put q4 4 (w.variance >>> (62 : Nat))).advancePC = _
    rw [pcAdvance base 4 _ rfl]
  apply fetchedStep base q5 q29 ⟨5, by decide⟩ e.image e.running rfl rfl
  · change (if ((w.variance >>> (62 : Nat)) == 0#64) != true then
      q5.setPC (q5.pc + 96) else q5.advancePC) = _
    have b : (w.variance >>> (62 : Nat) == 0#64) = false :=
      beq_eq_false_iff_ne.mpr varOverflow
    have nz : ((w.variance >>> (62 : Nat) == 0#64) != true) = true := by
      rw [b]
      rfl
    rw [if_pos nz]
    exact branchTo base 5 29 q5 rfl 96 rfl
  exact tail


set_option maxHeartbeats 1000000 in
private theorem rejectsShift (base : Word) (s q : State) (e : Entry base s)
    (pc : q.pc = addr base 18) (mem : q.mem = s.mem) (live : q.status = .Running)
    (conn : get q 0 = ptr s 0)
    (sum : get q 3 = adjustedSum s)
    (regs : ∀ r : BitVec 5, 7 ≤ r.toNat → ptr q r = ptr s r) (amb : platform q = platform s)
    (cap : backoff (inputs s).count < 64)
    (shiftOverflow : outputPeriod s >>> backoff (inputs s).count ≠ adjustedSum s)
    (ref : result (inputs s) = (2, none)) :
    ∃ t, Fetched (program base) q
      ((addr base 18, some (ptr s 0 + countOffset, 8), none) ::
       ([19, 20, 21, 22, 23, 24, 25].map (eventAt base)) ++
       [eventAt base 29, eventAt base 30]) t ∧
      t.mem = referenceMemory s ∧ PlatformReturn s t := by
  let value := (inputs s).count
  let n := backoff value
  let total := adjustedSum s
  let period := outputPeriod s
  let q19 := atPC base 19 (put q 4 value)
  let q20 := atPC base 20 (put q19 5 64)
  let q21 := atPC base 21 (q20.setPState (cmp value 64))
  let q22 := atPC base 22 q21
  let q23 := atPC base 23 (put q22 5 period)
  let q24 := atPC base 24 (put q23 6 (period >>> n))
  let q25 := atPC base 25 (q24.setPState (cmp (period >>> n) total))
  let q29 := atPC base 29 q25
  have im : HasImage base q.mem := mem ▸ e.image
  have eq3 (u : State) (r : BitVec 5) (v : Word) (h : get u 3 = total) (ne : 3#5 ≠ r) :
      get (put u r v) 3 = total := (preservedPut u r v 3 ne).trans h
  have t3 : get q24 3 = total := by
    change get (put q23 6#5 (period >>> n)) 3 = total
    apply eq3 _ _ _ _ (by decide)
    change get (put q22 5#5 period) 3 = total
    apply eq3 _ _ _ _ (by decide)
    change get (put (put q 4#5 value) 5#5 64) 3 = total
    rw [preservedPut _ _ _ _ (by decide), preservedPut _ _ _ _ (by decide)]
    exact sum
  have retained (r : BitVec 5) (h4 : r ≠ 4#5) (h5 : r ≠ 5#5) (h6 : r ≠ 6#5) :
      get q29 r = get q r := by
    change get (put (put (put (put q 4#5 value) 5#5 64) 5#5 period) 6#5 (period >>> n)) r = _
    rw [preservedPut _ _ _ _ h6, preservedPut _ _ _ _ h5,
      preservedPut _ _ _ _ h5, preservedPut _ _ _ _ h4]
  have saved (r : BitVec 5) (hr : 7 ≤ r.toNat) : ptr q29 r = ptr s r := by
    have h4 : r ≠ 4#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (4#5).toNat) hr
    have h5 : r ≠ 5#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (5#5).toNat) hr
    have h6 : r ≠ 6#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (6#5).toNat) hr
    exact (retained r h4 h5 h6).trans (regs r hr)
  obtain ⟨t, tail, memory, ret⟩ := finishFailure base s q29 e rfl mem live saved amb ref
  refine ⟨t, ?_, memory, ret⟩
  apply fetchedStep base q q19 ⟨18, by decide⟩ im live pc
  · change (q.pc, some (get q 0 + countOffset, 8), none) = _
    rw [conn, pc]
  · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 2296)) q = _
    rw [readAtReg q (ptr s 0 + countOffset) 4 0 2296 base 18 pc
      (by change get q 0 + countOffset = _; rw [conn]) (mem.symm ▸ e.readCount), mem]
    rfl
  apply fetchedStep base q19 q20 ⟨19, by decide⟩ im live rfl rfl
  · change (put q19 5 64).advancePC = _
    rw [pcAdvance base 19 _ rfl]
  apply fetchedStep base q20 q21 ⟨20, by decide⟩ im live rfl rfl
  · exact cmpStep base q20 20 4 5 value 64 rfl
      (by change get (put q19 5#5 64) 4#5 = _; rw [preservedPut _ _ _ _ (by decide)]; exact putRead _ _ _ (by decide))
      (putRead _ _ _ (by decide))
  apply fetchedStep base q21 q22 ⟨21, by decide⟩ im live rfl rfl
  · apply branchSkip base 21 32 q21 rfl
    change (cmp value 64).c = false
    rw [cmpCarry]
    exact decide_eq_false (Nat.not_le.mpr cap)
  apply fetchedStep base q22 q23 ⟨22, by decide⟩ im live rfl rfl
  · change (put q22 5 (shift64 (get q22 3) .LSL (get q22 4).toNat)).advancePC = _
    have r3 : get q22 3 = total := by
      change get (put (put q 4#5 value) 5#5 64) 3 = total
      rw [preservedPut _ _ _ _ (by decide), preservedPut _ _ _ _ (by decide)]
      exact sum
    have r4 : get q22 4 = BitVec.ofNat 64 n := by
      change get (put q19 5#5 64) 4#5 = BitVec.ofNat 64 value.toNat
      rw [preservedPut _ _ _ _ (by decide), BitVec.ofNat_toNat]
      exact putRead _ _ _ (by decide)
    rw [r3, r4, leftShiftVar total n cap, pcAdvance base 22 _ rfl]
    rfl
  apply fetchedStep base q23 q24 ⟨23, by decide⟩ im live rfl rfl
  · change (put q23 6 (shift64 (get q23 5) .LSR (get q23 4).toNat)).advancePC = _
    have r5 : get q23 5 = period := putRead _ _ _ (by decide)
    have r4 : get q23 4 = BitVec.ofNat 64 n := by
      change get (put q22 5#5 period) 4#5 = _
      rw [preservedPut _ _ _ _ (by decide)]
      change get (put q19 5#5 64) 4#5 = BitVec.ofNat 64 value.toNat
      rw [preservedPut _ _ _ _ (by decide), BitVec.ofNat_toNat]
      exact putRead _ _ _ (by decide)
    rw [r5, r4, rightShiftVar period n cap, pcAdvance base 23 _ rfl]
  apply fetchedStep base q24 q25 ⟨24, by decide⟩ im live rfl rfl
  · exact cmpStep base q24 24 6 3 (period >>> n) total rfl (putRead _ _ _ (by decide)) t3
  apply fetchedStep base q25 q29 ⟨25, by decide⟩ im live rfl rfl
  · apply branchCond base 25 29 16 q25 rfl (by decide)
    change ConditionHolds .NE (cmp (period >>> n) total) = true
    rw [condNE]
    exact decide_eq_true shiftOverflow
  exact tail

private theorem rejectsCount (base : Word) (s q : State) (e : Entry base s)
    (pc : q.pc = addr base 18) (mem : q.mem = s.mem) (live : q.status = .Running)
    (conn : get q 0 = ptr s 0)
    (regs : ∀ r : BitVec 5, 7 ≤ r.toNat → ptr q r = ptr s r) (amb : platform q = platform s)
    (countOverflow : 64 ≤ backoff (inputs s).count)
    (ref : result (inputs s) = (2, none)) :
    ∃ t, Fetched (program base) q
      ((addr base 18, some (ptr s 0 + countOffset, 8), none) ::
       ([19, 20, 21].map (eventAt base)) ++
       [eventAt base 29, eventAt base 30]) t ∧
      t.mem = referenceMemory s ∧ PlatformReturn s t := by
  let value := (inputs s).count
  let q19 := atPC base 19 (put q 4 value)
  let q20 := atPC base 20 (put q19 5 64)
  let q21 := atPC base 21 (q20.setPState (cmp value 64))
  let q29 := atPC base 29 q21
  have im : HasImage base q.mem := mem ▸ e.image
  have saved (r : BitVec 5) (hr : 7 ≤ r.toNat) : ptr q29 r = ptr s r := by
    have h4 : r ≠ 4#5 := by intro he; subst r; exact (by decide : ¬ 7 ≤ (4#5).toNat) hr
    have h5 : r ≠ 5#5 := by intro he; subst r; exact (by decide : ¬ 7 ≤ (5#5).toNat) hr
    change get (put (put q 4#5 value) 5#5 64) r = _
    rw [preservedPut _ _ _ _ h5, preservedPut _ _ _ _ h4]
    exact regs r hr
  obtain ⟨t, tail, memory, ret⟩ := finishFailure base s q29 e rfl mem live saved amb ref
  refine ⟨t, ?_, memory, ret⟩
  apply fetchedStep base q q19 ⟨18, by decide⟩ im live pc
  · change (q.pc, some (get q 0 + countOffset, 8), none) = _
    rw [conn, pc]
  · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 2296)) q = _
    rw [readAtReg q (ptr s 0 + countOffset) 4 0 2296 base 18 pc
      (by change get q 0 + countOffset = _; rw [conn]) (mem.symm ▸ e.readCount), mem]
    rfl
  apply fetchedStep base q19 q20 ⟨19, by decide⟩ im live rfl rfl
  · change (put q19 5 64).advancePC = _
    rw [pcAdvance base 19 _ rfl]
  apply fetchedStep base q20 q21 ⟨20, by decide⟩ im live rfl rfl
  · exact cmpStep base q20 20 4 5 value 64 rfl
      (by change get (put q19 5#5 64) 4#5 = _; rw [preservedPut _ _ _ _ (by decide)]; exact putRead _ _ _ (by decide))
      (putRead _ _ _ (by decide))
  apply fetchedStep base q21 q29 ⟨21, by decide⟩ im live rfl rfl
  · apply branchCond base 21 29 32 q21 rfl (by decide)
    change (cmp value 64).c = true
    rw [cmpCarry]
    exact decide_eq_true countOverflow
  exact tail

private theorem rejectsDelay (base : Word) (s q : State) (e : Entry base s)
    (pc : q.pc = addr base 11) (mem : q.mem = s.mem) (live : q.status = .Running)
    (conn : get q 0 = ptr s 0) (space : get q 1 = (inputs s).space)
    (variance : get q 3 = basePeriod (inputs s).variance) (smooth : get q 4 = (inputs s).smooth)
    (regs : ∀ r : BitVec 5, 7 ≤ r.toNat → ptr q r = ptr s r) (amb : platform q = platform s)
    (smoothFits : ¬ (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat)
    (delayOverflow : (adjustedSum s).toNat < (smoothSum s).toNat)
    (app : (inputs s).space = 2) (ref : result (inputs s) = (2, none)) :
    ∃ t, Fetched (program base) q
      (routeTrace base s ++ [eventAt base 29, eventAt base 30]) t ∧
      t.mem = referenceMemory s ∧ PlatformReturn s t := by
  let w := inputs s
  let sum := smoothSum s
  let q12 := atPC base 12 ((put q 3 sum).setPState (AddWithCarry64 (basePeriod w.variance) w.smooth false).2)
  let q13 := atPC base 13 q12
  let q14 := atPC base 14 (q13.setPState (cmp w.space 2))
  have im : HasImage base q.mem := mem ▸ e.image
  have continuation {trace : List Event} {t : State} (tail : Fetched (program base) q14 trace t) :
      Fetched (program base) q (eventAt base 11 :: eventAt base 12 :: eventAt base 13 :: trace) t := by
    apply fetchedStep base q q12 ⟨11, by decide⟩ im live pc
    · simp [observe, inst, instructions, eventAt, pc]
    · exact addWithFlags base q 11 _ _ pc variance smooth
    apply fetchedStep base q12 q13 ⟨12, by decide⟩ im live rfl rfl
    · apply branchSkip base 12 68 q12 rfl
      change ConditionHolds .CS (AddWithCarry64 (basePeriod w.variance) w.smooth false).2 = false
      rw [carryTrue]
      exact decide_eq_false smoothFits
    apply fetchedStep base q13 q14 ⟨13, by decide⟩ im live rfl rfl
    · exact cmpSpaceStep base q13 13 w.space rfl
        (by change get (put q 3 sum) 1 = w.space; rw [preservedPut _ _ _ _ (by decide)]; exact space)
    exact tail
  have q14get (r : BitVec 5) (h : r ≠ 3#5) : get q14 r = get q r := by
    change get (put q 3 sum) r = _
    exact preservedPut q 3 sum r h
  have q14first : get q14 0 = ptr s 0 := (q14get 0 (by decide)).trans conn
  have q14sum : get q14 3 = sum := putRead _ _ _ (by decide)
  have q14regs (r : BitVec 5) (hr : 7 ≤ r.toNat) : ptr q14 r = ptr s r := by
    have hn : r ≠ 3#5 := by intro h; subst r; exact (by decide : ¬ 7 ≤ (3#5).toNat) hr
    exact (q14get r hn).trans (regs r hr)
  let q15 := atPC base 15 q14
  let q16 := atPC base 16 (put q15 4 w.delay)
  let q17 := atPC base 17 ((put q16 3 (sum+w.delay)).setPState (AddWithCarry64 sum w.delay false).2)
  let q29 := atPC base 29 q17
  have sumEq : adjustedSum s = sum+w.delay := by
    change sum + (if w.space = 2 then w.delay else 0) = _
    rw [if_pos app]
  have saved (r : BitVec 5) (hr : 7 ≤ r.toNat) : ptr q29 r = ptr s r := by
    have h3 : r ≠ 3#5 := by intro he; subst r; exact (by decide : ¬ 7 ≤ (3#5).toNat) hr
    have h4 : r ≠ 4#5 := by intro he; subst r; exact (by decide : ¬ 7 ≤ (4#5).toNat) hr
    change get (put (put q15 4#5 w.delay) 3#5 (sum+w.delay)) r = _
    rw [preservedPut _ _ _ _ h3, preservedPut _ _ _ _ h4]
    exact q14regs r hr
  obtain ⟨t, tail, memory, ret⟩ := finishFailure base s q29 e rfl mem live saved amb ref
  refine ⟨t, ?_, memory, ret⟩
  unfold routeTrace
  have app' : (inputs s).space = 2 := app
  rw [if_pos app']
  apply continuation
  apply fetchedStep base q14 q15 ⟨14, by decide⟩ im live rfl rfl
  · apply branchSkip base 14 16 q14 rfl
    change ConditionHolds .NE (cmp w.space 2) = false
    rw [condNE]
    exact decide_eq_false (fun contra => contra app)
  apply fetchedStep base q15 q16 ⟨15, by decide⟩ im live rfl
  · change (addr base 15, some (get q15 0 + delayOffset, 8), none) = _
    rw [show get q15 0 = ptr s 0 from q14first]
  · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 2096)) q15 = _
    rw [readAtReg q15 (ptr s 0 + delayOffset) 4 0 2096 base 15 rfl
      (by change get q14 0 + delayOffset = _; rw [q14first]) (mem.symm ▸ e.readDelay),
      show q15.mem = s.mem from mem]
    rfl
  apply fetchedStep base q16 q17 ⟨16, by decide⟩ im live rfl rfl
  · exact addWithFlags base q16 16 sum w.delay rfl
      (by change get (put q15 4 w.delay) 3 = _; rw [preservedPut _ _ _ _ (by decide)]; exact q14sum)
      (by change get (put q15 4 w.delay) 4 = w.delay; exact putRead _ _ _ (by decide))
  apply fetchedStep base q17 q29 ⟨17, by decide⟩ im live rfl rfl
  · apply branchCond base 17 29 48 q17 rfl (by decide)
    change ConditionHolds .CS (AddWithCarry64 sum w.delay false).2 = true
    rw [carryTrue]
    exact decide_eq_true (sumEq ▸ delayOverflow)
  exact tail

private theorem overflowLength (base : Word) (s : State) : (overflowTrace base s).length ≤ 29 := by
  unfold overflowTrace
  dsimp only
  split
  · simp
  split
  · simp
  split <;> unfold routeTrace <;> split <;> simp <;> split <;> decide

theorem overflow_platform :
  ∀ base s, Entry base s → (inputs s).space.toNat ≤ 2 → result (inputs s) = (2, none) →
    ∃ t, Fetched (program base) s (overflowTrace base s) t ∧
      t.mem = referenceMemory s ∧ PlatformReturn s t ∧ (overflowTrace base s).length ≤ 29 := by
  intro base s e valid ref
  have bound := overflowLength base s
  by_cases varFail : (inputs s).variance >>> (62 : Nat) ≠ 0
  · obtain ⟨t, trace, mem, ret⟩ := rejectsVariance base s e valid varFail ref
    exact ⟨t, by simpa only [overflowTrace, if_pos varFail] using trace, mem, ret, bound⟩
  · have varFit : (inputs s).variance >>> (62 : Nat) = 0 := Classical.not_not.mp varFail
    obtain ⟨q, start, pc, mem, live, conn, space, out, var, smooth, regs, amb⟩ :=
      fetchedBeforeFirstAdd base s e valid varFit
    by_cases smoothFail : (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat
    · obtain ⟨t, tail, memory, ret⟩ := rejectsSmooth base s q e pc mem live var smooth regs amb smoothFail ref
      refine ⟨t, ?_, memory, ret, bound⟩
      have hs := smoothFail
      unfold smoothSum at hs
      simpa only [overflowTrace, if_neg varFail, if_pos hs, List.append_assoc] using joinTrace start tail
    · by_cases delayFail : (adjustedSum s).toNat < (smoothSum s).toNat
      · have app : (inputs s).space = 2 := by
          apply Classical.byContradiction
          intro notApp
          unfold adjustedSum at delayFail
          rw [if_neg notApp] at delayFail
          change (smoothSum s + 0#64).toNat < (smoothSum s).toNat at delayFail
          rw [BitVec.add_zero] at delayFail
          omega
        obtain ⟨t, tail, memory, ret⟩ :=
          rejectsDelay base s q e pc mem live conn space var smooth regs amb smoothFail delayFail app ref
        refine ⟨t, ?_, memory, ret, bound⟩
        have hs := smoothFail
        have hd := delayFail
        unfold smoothSum at hs
        unfold adjustedSum smoothSum at hd
        simpa only [overflowTrace, if_neg varFail, if_neg hs, if_pos hd, List.append_assoc] using joinTrace start tail
      · by_cases countFail : 64 ≤ backoff (inputs s).count
        · obtain ⟨q', middle, pc', mem', live', conn', _, _, regs', amb'⟩ :=
            fetchedToBackoff base s q e pc mem live conn space out var smooth regs amb smoothFail delayFail
          obtain ⟨t, tail, memory, ret⟩ :=
            rejectsCount base s q' e pc' mem' live' conn' regs' amb' countFail ref
          refine ⟨t, ?_, memory, ret, bound⟩
          have hs := smoothFail
          have hd := delayFail
          unfold smoothSum at hs
          unfold adjustedSum smoothSum at hd
          simpa only [overflowTrace, if_neg varFail, if_neg hs, if_neg hd, if_pos countFail,
            List.append_assoc] using joinTrace start (joinTrace middle tail)
        · have shiftFail : outputPeriod s >>> backoff (inputs s).count ≠ adjustedSum s := by
            intro shiftFit
            have h := ref
            rw [← checkedPeriod_eq] at h
            change (if 2 < (inputs s).space.toNat ∨ (inputs s).variance >>> (62 : Nat) ≠ 0 then
              (2, none) else if (smoothSum s).toNat < (basePeriod (inputs s).variance).toNat ∨
                (adjustedSum s).toNat < (smoothSum s).toNat ∨
                64 ≤ backoff (inputs s).count ∨ outputPeriod s >>> backoff (inputs s).count ≠ adjustedSum s then (2, none)
              else (0, some (outputPeriod s))) = (2, none) at h
            simp [show ¬ 2 < (inputs s).space.toNat by omega, varFit, smoothFail, delayFail, countFail, shiftFit] at h
          obtain ⟨q', middle, pc', mem', live', conn', _, sum, regs', amb'⟩ :=
            fetchedToBackoff base s q e pc mem live conn space out var smooth regs amb smoothFail delayFail
          obtain ⟨t, tail, memory, ret⟩ :=
            rejectsShift base s q' e pc' mem' live' conn' sum regs' amb' (Nat.lt_of_not_ge countFail) shiftFail ref
          refine ⟨t, ?_, memory, ret, bound⟩
          have hs := smoothFail
          have hd := delayFail
          unfold smoothSum at hs
          unfold adjustedSum smoothSum at hd
          simpa only [overflowTrace, if_neg varFail, if_neg hs, if_neg hd, if_neg countFail, List.append_assoc] using
            joinTrace start (joinTrace middle tail)

theorem overflow_equal : ExpectedOverflow := by
  intro base s e valid ref
  obtain ⟨t,run,mem,done,bound⟩ := overflow_platform base s e valid ref
  exact ⟨t,run,mem,done.normal,bound⟩

#print axioms overflow_equal

end Quic.PTOPeriodUncapped.ARM64
