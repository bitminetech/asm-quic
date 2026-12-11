import Expected.QuicRangeInsertARM64Call
import Proofs.QuicRangeInsertARM64Entry
import Proofs.QuicRangeInsertARM64Exit

namespace Quic.RangeInsert.ARM64
open Arm64

private theorem perm_write8 (m : Memory) (a q : Word) (v : BitVec 8) :
    (m.write8 a v).perm q = m.perm q := by
  by_cases eq : q = a
  · subst q
    unfold Memory.perm Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simp [Memory.perm, Memory.write8, eq]

private theorem lazy_write8 (m : Memory) (a q : Word) (v : BitVec 8)
    (h : m.isLazyFree q = false) : (m.write8 a v).isLazyFree q = false := by
  by_cases eq : q = a
  · subst q
    unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simpa [Memory.isLazyFree, Memory.write8, eq] using h

private theorem allPerm_write8 (m : Memory) (p : Option Perm → Bool) (a q : Word)
    (v : BitVec 8) (n : Nat) : (m.write8 a v).allPerm p q n = m.allPerm p q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm_write8, ih]

private theorem nonLazy_write8 (m : Memory) (a q : Word) (v : BitVec 8) (n : Nat)
    (h : m.allNoLazyFree q n = true) : (m.write8 a v).allNoLazyFree q n = true := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
      simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at ⊢ h
      exact ⟨lazy_write8 m a q v h.1, ih _ h.2⟩

private theorem writable_write64 (m : Memory) (a q v : Word) (n : Nat) :
    (m.write64 a v).canWrite q n = m.canWrite q n := by
  simp [Memory.canWrite, Memory.write64, allPerm_write8]

private theorem readable_write8 (m : Memory) (a q : Word) (v : BitVec 8) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 a v).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true, allPerm_write8] at ⊢ h
  exact ⟨h.1, nonLazy_write8 _ _ _ _ _ h.2⟩

private theorem readable_write64 (m : Memory) (a q v : Word) (n : Nat)
    (h : m.canRead q n = true) : (m.write64 a v).canRead q n = true := by
  unfold Memory.write64
  repeat' apply readable_write8
  exact h

private theorem appendTrace {base : Word} {es fs : List Event} {s t u : State}
    (trace : Traced base es s t) (tail : Traced base fs t u) : Traced base (es ++ fs) s u := by
  induction trace with
  | nil => exact tail
  | next pc seen step _ ih => exact .next pc seen step (ih tail)

private theorem scaled (idx : Word) :
    idx <<< (4 : Nat) = BitVec.ofNat 64 (16 * idx.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem stride (space : Word) (cursor : Nat) :
    rangeAddr space (cursor + 1) = rangeAddr space cursor + 16 := by
  unfold rangeAddr
  rw [Nat.mul_succ, BitVec.ofNat_add]
  simp [BitVec.add_assoc]

private theorem sub16 (space : Word) (cursor : Nat) :
    rangeAddr space (cursor + 1) - 16 = rangeAddr space cursor := by
  rw [stride]
  bv_omega

private theorem sub8 (space : Word) (cursor : Nat) :
    rangeAddr space (cursor + 1) - 8 = rangeAddr space cursor + 8 := by
  rw [stride]
  bv_omega

private theorem cursorDec (a : Word) (positive : 0 < a.toNat) :
    (a - 1).toNat = a.toNat - 1 := by
  apply BitVec.toNat_sub_of_le
  simpa [BitVec.le_def] using (show 1 ≤ a.toNat by omega)

private theorem regNot (r clobber : BitVec 5) (h : 9 ≤ r.toNat) (small : clobber.toNat < 9) :
    r ≠ clobber := fun same => Nat.not_lt_of_ge (same ▸ h) small

private structure Head (base space index pn count : Word) (cursor : Nat) (s : State) : Prop where
  image : HasImage base s.mem
  live : s.status = .Running
  pc : s.pc = base + 56
  spaceReg : w s 0 = space
  indexReg : w s 1 = index
  pnReg : w s 2 = pn
  countReg : w s 3 = count
  rangeReg : w s 4 = space + 80
  cursorReg : (w s 5).toNat = cursor
  permissions : EndpointPerm base space s.mem
  countWrite : s.mem.canWrite (space + 72) 8 = true

private theorem permissionsAfter (base space : Word) (m : Memory) (cursor : Nat)
    (prior : EndpointPerm base space m) : EndpointPerm base space (copyRange m space cursor) := by
  intro j bound half which addr
  obtain ⟨rd, wr, apart⟩ := prior j bound half which
  refine ⟨?_, ?_, apart⟩
  · unfold copyRange
    exact readable_write64 _ _ _ _ _ (readable_write64 _ _ _ _ _ rd)
  · simpa [copyRange, writable_write64] using wr

private theorem copyStep {base space index pn count : Word} {cursor : Nat} {s : State}
    (head : Head base space index pn count cursor s) (cap : cursor < 12)
    (more : index.toNat < cursor) :
    ∃ t, Traced base (iterationTrace base (rangeAddr space cursor)) s t ∧
      Head base space index pn count (cursor - 1) t ∧
      t.mem = copyRange s.mem space cursor ∧ t.sp = s.sp ∧
      (∀ r : BitVec 5, 9 ≤ r.toNat → t.regs.read r = s.regs.read r) := by
  have dest : destination s = rangeAddr space cursor := by
    unfold destination rangeAddr
    rw [scaled, head.rangeReg, head.cursorReg]
  have srcBound : cursor - 1 < 12 := by omega
  have positive : 0 < cursor := by omega
  have fromPrev : cursor - 1 + 1 = cursor := by omega
  have lowSrc : rangeAddr space cursor - 16 = rangeAddr space (cursor - 1) := by
    simpa only [fromPrev] using sub16 space (cursor - 1)
  have highSrc : rangeAddr space cursor - 8 = rangeAddr space (cursor - 1) + 8 := by
    simpa only [fromPrev] using sub8 space (cursor - 1)
  obtain ⟨lowRead, _, _⟩ := head.permissions (cursor - 1) srcBound 0 (.inl rfl)
  obtain ⟨highRead, _, _⟩ := head.permissions (cursor - 1) srcBound 8 (.inr rfl)
  obtain ⟨_, lowWrite, lowApart⟩ := head.permissions cursor cap 0 (.inl rfl)
  obtain ⟨_, highWrite, highApart⟩ := head.permissions cursor cap 8 (.inr rfl)
  have avail : IterationAvailable s := by
    simp only [IterationAvailable, dest, lowSrc, highSrc]
    exact ⟨by simpa using lowRead, highRead, by simpa using lowWrite, highWrite⟩
  have stores : StoreDisjointImage base s := by
    intro j i hj hi
    rw [dest]
    exact ⟨by simpa using lowApart j hj i hi, highApart j hj i hi⟩
  have next : (w s 1).toNat < (w s 5).toNat := by rw [head.indexReg, head.cursorReg]; exact more
  obtain ⟨t, trace, pc, live, mem, sp, cursorReg, reg⟩ :=
    iteration base s head.image head.live head.pc next avail stores
  rw [dest] at trace
  have memEq : t.mem = copyRange s.mem space cursor := by simp [mem, copied, copyRange, dest]
  have image : HasImage base t.mem := by
    rw [memEq]
    unfold copyRange
    apply preserveImage64 _ highApart
    apply preserveImage64 head.image
    simpa using lowApart
  refine ⟨t, trace, ⟨image, live, pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, memEq, sp, ?_⟩
  · exact (reg 0 (by decide) (by decide) (by decide) (by decide)).trans head.spaceReg
  · exact (reg 1 (by decide) (by decide) (by decide) (by decide)).trans head.indexReg
  · exact (reg 2 (by decide) (by decide) (by decide) (by decide)).trans head.pnReg
  · exact (reg 3 (by decide) (by decide) (by decide) (by decide)).trans head.countReg
  · exact (reg 4 (by decide) (by decide) (by decide) (by decide)).trans head.rangeReg
  · have pos : 0 < (w s 5).toNat := by rw [head.cursorReg]; exact positive
    rw [cursorReg, cursorDec (w s 5) pos, head.cursorReg]
  · rw [memEq]
    exact permissionsAfter base space s.mem cursor head.permissions
  · simpa [memEq, copyRange, writable_write64] using head.countWrite
  · intro r h
    exact reg r (regNot r 5 h (by decide)) (regNot r 6 h (by decide))
      (regNot r 7 h (by decide)) (regNot r 8 h (by decide))

private theorem allCopies {base space index pn count : Word} (fuel cursor : Nat) (s : State)
    (head : Head base space index pn count cursor s) (cap : cursor < 12)
    (enough : index.toNat + fuel ≤ cursor) :
    ∃ t, Traced base (loopTrace base space cursor fuel) s t ∧
      Head base space index pn count (cursor - fuel) t ∧
      t.mem = copyRanges space cursor s.mem fuel ∧ t.sp = s.sp ∧
      (∀ r : BitVec 5, 9 ≤ r.toNat → t.regs.read r = s.regs.read r) := by
  induction fuel generalizing cursor s with
  | zero => exact ⟨s, .nil s, head, rfl, rfl, fun _ _ => rfl⟩
  | succ fuel ih =>
    obtain ⟨mid, step, next, mem, sp, regs⟩ := copyStep head cap (by omega)
    obtain ⟨t, run, final, mem', sp', regs'⟩ := ih (cursor - 1) mid next (by omega) (by omega)
    refine ⟨t, appendTrace step run, ?_, ?_, sp'.trans sp, fun r h => (regs' r h).trans (regs r h)⟩
    · simpa only [show cursor - (fuel + 1) = cursor - 1 - fuel by omega] using final
    · simpa only [copyRanges, ← mem] using mem'

private theorem finish {base space index pn count : Word} {s : State}
    (head : Head base space index pn count index.toNat s) (cap : index.toNat < 12)
    (countApart : Apart base (space + 72)) :
    ∃ t, Traced base (exitTrace base (rangeAddr space index.toNat) space) s t ∧
      t.pc = w s 30 ∧ t.status = .Running ∧ t.sp = s.sp ∧ w t 0 = 0 ∧
      t.mem = ((s.mem.write64 (rangeAddr space index.toNat) pn).write64
        (rangeAddr space index.toNat + 8) pn).write64 (space + 72) (count + 1) ∧
      (∀ r : BitVec 5, 9 ≤ r.toNat → t.regs.read r = s.regs.read r) := by
  have slot : singleton s = rangeAddr space index.toNat := by
    unfold singleton rangeAddr
    rw [scaled, head.rangeReg, head.indexReg]
  have avail : ExitAvailable base s := by
    simp only [ExitAvailable, slot, head.spaceReg, List.mem_cons, List.not_mem_nil, or_false]
    intro a ha
    rcases ha with rfl | rfl | rfl
    · obtain ⟨_, h, d⟩ := head.permissions index.toNat cap 0 (.inl rfl)
      exact ⟨by simpa using h, fun i j hi hj => by simpa using d i hi j hj⟩
    · obtain ⟨_, w, a⟩ := head.permissions index.toNat cap 8 (.inr rfl)
      exact ⟨w, fun i j hi hj => a i hi j hj⟩
    · exact ⟨head.countWrite, fun i j hi hj => countApart i hi j hj⟩
  have done : (w s 5).toNat ≤ (w s 1).toNat := by rw [head.cursorReg, head.indexReg]; exact Nat.le_refl _
  obtain ⟨t, trace, pc, live, mem, sp, status, regs⟩ := exit base s head.image head.live head.pc done avail
  refine ⟨t, ?_, pc, live, sp, status, ?_, ?_⟩
  · simpa only [slot, head.spaceReg] using trace
  · simpa only [exitMemory, slot, head.pnReg, head.countReg, head.spaceReg] using mem
  · intro r h
    exact regs r (regNot r 0 h (by decide)) (regNot r 3 h (by decide)) (regNot r 6 h (by decide))

private theorem entryLength (base : Word) (s : State) : (entryTrace base s).length ≤ 14 := by
  unfold entryTrace
  by_cases a : 12 < (entryCount s).toNat
  · simp [a]
  · by_cases b : (entryCount s).toNat < (entryIndex s).toNat
    · simp [a, b]
    · by_cases c : (entryIndex s).toNat = 12
      · have full : ¬ (entryCount s).toNat < 12 := by omega
        simp [a, b, c, full]
      · by_cases d : (entryCount s).toNat < 12 <;> simp [a, b, c, d]

private theorem copyLength (base space : Word) (cursor fuel : Nat) :
    (loopTrace base space cursor fuel).length = 9 * fuel := by
  induction fuel generalizing cursor with
  | zero => rfl
  | succ fuel ih =>
    simp [loopTrace, iterationTrace, ih]
    omega

theorem call : CallExpected := by
  intro base s start
  obtain ⟨head, entryRun, mem, stack, live, regs, waiting, terminal⟩ :=
    entry base s start.image start.live start.pc start.countReadable start.indexReadable start.pnReadable
  let n := (entryCount s).toNat
  let i := (entryIndex s).toNat
  let cursor := (adjustedCount s).toNat
  by_cases active : n ≤ 12 ∧ i ≤ n ∧ i < 12
  · have go : entryActive s := ⟨⟨active.1, active.2.1⟩, active.2.2⟩
    obtain ⟨atLoop, spaceReg, indexReg, pnReg, countReg, rangeReg, curReg⟩ := waiting go
    have ready : Head base (w s 0) (entryIndex s) (entryPN s) (adjustedCount s) cursor head :=
      ⟨mem ▸ start.image, live, atLoop, spaceReg, indexReg, pnReg, countReg, rangeReg,
        congrArg BitVec.toNat curReg, mem ▸ start.endpoints, mem ▸ start.countWritable⟩
    have last : cursor = min n 11 := by
      unfold cursor adjustedCount
      change (if n < 12 then entryCount s else entryCount s - 1).toNat = _
      by_cases small : n < 12
      · rw [if_pos small]
        change n = min n 11
        omega
      · rw [if_neg small, cursorDec (entryCount s) (by change 0 < n; omega)]
        change n - 1 = min n 11
        omega
    have cap : cursor < 12 := by omega
    have fits : i ≤ cursor := by omega
    obtain ⟨mid, copies, next, mem', sp', regs'⟩ :=
      allCopies (cursor - i) cursor head ready cap (by change i + (cursor - i) ≤ cursor; omega)
    have atEnd : cursor - (cursor - i) = i := by omega
    rw [atEnd] at next
    obtain ⟨t, final, returnPC, running, finalSp, code, finalMem, finalRegs⟩ :=
      finish next active.2.2 start.countApart
    have trace := appendTrace (appendTrace entryRun copies) final
    have pc : t.pc = w s 30 :=
      returnPC.trans ((regs' 30 (by decide)).trans (regs 30 (by decide)))
    change (entryCount s).toNat ≤ 12 ∧ (entryIndex s).toNat ≤ (entryCount s).toNat ∧
      (entryIndex s).toNat < 12 at active
    have traceEq : callTrace base s =
        entryTrace base s ++ loopTrace base (w s 0) cursor (cursor - i) ++
        exitTrace base (rangeAddr (w s 0) i) (w s 0) := if_pos active
    refine ⟨t, traceEq ▸ trace, ?_, pc, finalSp.trans (sp'.trans stack), running, ?_, ?_, ?_⟩
    · rw [traceEq, List.length_append, List.length_append, copyLength]
      have a := entryLength base s
      have b : (exitTrace base (rangeAddr (w s 0) i) (w s 0)).length = 9 := rfl
      omega
    · rw [code]
      have valid : valid (entryCount s).toNat (entryIndex s).toNat := go.1
      simp [Quic.RangeInsert.status, if_pos valid]
    · unfold callMemory
      rw [if_pos active, finalMem, mem', mem]
    · intro r h
      exact (finalRegs r h).trans ((regs' r h).trans (regs r (by omega)))
  · have no : ¬ entryActive s := fun q => active ⟨q.1.1, q.1.2, q.2⟩
    obtain ⟨ret, code⟩ := terminal no
    change ¬ ((entryCount s).toNat ≤ 12 ∧ (entryIndex s).toNat ≤ (entryCount s).toNat ∧
      (entryIndex s).toNat < 12) at active
    have traceEq : callTrace base s = entryTrace base s := if_neg active
    refine ⟨head, traceEq ▸ entryRun, ?_, ret, stack, live, ?_, ?_, ?_⟩
    · rw [traceEq]
      exact Nat.le_trans (entryLength base s) (by decide)
    · rw [code]
      by_cases good : entryValid s
      · have yes : valid (entryCount s).toNat (entryIndex s).toNat := good
        simp [good, Quic.RangeInsert.status, if_pos yes]
      · have denied : ¬ valid (entryCount s).toNat (entryIndex s).toNat := good
        simp [good, Quic.RangeInsert.status, if_neg denied]
    · exact mem.trans (if_neg active).symm
    · intro r h
      exact regs r (by omega)

end Quic.RangeInsert.ARM64
