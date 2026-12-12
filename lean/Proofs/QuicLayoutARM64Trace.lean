import Proofs.QuicLayoutARM64Short

namespace Quic.Layout.ARM64

open Arm64 Quic.Baseline Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def operands : Instr → List Reg
  | .ldr _ _ _ _ (.Offset cursor _) => [cursor]
  | .str _ value (.Offset cursor _) => [cursor, value]
  | .addSubImm _ _ _ base _ _ | .logicalImm _ _ _ base _ => [base]
  | .bitfield _ _ rd base _ _ => [rd,base]
  | .addSubShift _ _ _ left right _ _ | .logicalShift _ _ _ left right _ _ => [left,right]
  | .dataProc3 _ _ _ left right accum => [left,right,accum]
  | .moveWide _ .MOVK rd _ _ => [rd]
  | .cbz _ _ r _ | .ret r => [r]
  | _ => []

private def setsFlags : Instr → Bool
  | .addSubImm _ .SUBS _ _ _ _ | .addSubShift _ .SUBS _ _ _ _ _
  | .addSubImm _ .ADDS _ _ _ _ | .addSubShift _ .ADDS _ _ _ _ _
  | .logicalShift _ .ANDS _ _ _ _ _ | .logicalShift _ .BICS _ _ _ _ _ => true
  | _ => false

private def needsFlags : Instr → Bool
  | .bCond .. => true
  | _ => false

private def regKnownAt (k : Nat) : Reg → Bool
  | .xzr => true
  | .sp => false
  | .gpr n => n == 0 || n == 1 || n == 2 || n == 30 ||
    (k < 94 && ((n == 9 && decide (1 ≤ k)) ||
      (n == 10 && decide (20 ≤ k)) ||
      (n == 11 && decide (25 ≤ k)) ||
      (n == 12 && decide (29 ≤ k)) ||
      (n == 13 && decide (40 ≤ k)) ||
      (n == 3 && decide (79 ≤ k))))

private def flagsKnown (k : Nat) : Bool := decide (2 ≤ k ∧ k < 94)

private def trackedRegs : List Reg := [.xzr, .gpr 0, .gpr 1, .gpr 2, .gpr 30, .gpr 3,
    .gpr 9, .gpr 10, .gpr 11, .gpr 12, .gpr 13]

private def successorSafe (k : Nat) (i : Instr) (j : Nat) : Bool :=
  (!(flagsKnown j) || flagsKnown k || setsFlags i) &&
  trackedRegs.all fun r =>
    !(regKnownAt j r) || regKnownAt k r || decide (r = destination i)

private def loadForm : Instr → Bool
  | .ldr _ _ _ (.gpr _) _ => true
  | .ldr .. => false
  | _ => true

private def nonStore : Instr → Bool
  | .str .. => false
  | _ => true

private def publicReady (k : Nat) (i : Instr) : Bool :=
  loadForm i && (operands i).all (regKnownAt k) &&
  (!needsFlags i || flagsKnown k) &&
  (if k < 78 then nonStore i else true) &&
  (match i with
  | .ret .. => true
  | _ => successorSafe k i (k + 1) && successorSafe k i (k + (branchOffset i).toNat / 4))

private theorem checkedPublicReady :
    ((List.finRange words.length).all fun k =>
      ((decode words[k.val]).map (publicReady k.val)).getD false) = true := by
  decide +kernel

private def SameOperands (i : Instr) (a b : State) : Prop :=
  ∀ r ∈ operands i, a.readReg64 r = b.readReg64 r

private def SameLoad (i : Instr) (a b : State) : Prop :=
  match i with
  | .ldr .W64 .X64 false _ (.Offset (.gpr breg) off) =>
    a.mem.read64 (a.readReg64 (.gpr breg) + off) =
      b.mem.read64 (b.readReg64 (.gpr breg) + off)
  | _ => True

private structure PairEffect (i : Instr) (a b x y : State) : Prop where
  seen : observe a i = observe b i
  nextPC : x.pc = y.pc
  destination : x.readReg64 (ARM64.destination i) = y.readReg64 (ARM64.destination i)
  flags : a.pstate = b.pstate ∨ setsFlags i = true → x.pstate = y.pstate
  memory : nonStore i = true → x.mem = a.mem ∧ y.mem = b.mem

private theorem destinationsEqual (a b : State) (r : Reg) (val : Address) :
    (a.writeReg64 r val).readReg64 r = (b.writeReg64 r val).readReg64 r := by
  cases r with
  | sp | xzr => rfl
  | gpr n =>
    change (if n == 31#5 then _ else (if n == 31#5 then a.regs else a.regs.write n val).read n) =
      (if n == 31#5 then _ else (if n == 31#5 then b.regs else b.regs.write n val).read n)
    by_cases hz : (n == 31#5) = true
    · simp only [hz, if_true]
    · simp only [if_neg hz, RegFile.read, RegFile.write, if_true]

private def writeThen (s : State) (r : Reg) (v : Address) (flags : Option PState) : State :=
  (match flags with
    | none => s.writeReg64 r v
    | some f => (s.writeReg64 r v).setPState f).advancePC

private theorem pairWrite (i : Instr) (a b : State) (r : Reg) (v : Address) (f : Option PState)
    (pc : a.pc = b.pc) (obs : observe a i = observe b i)
    (reg : destination i = r) (written : setsFlags i = true → f.isSome = true) :
    PairEffect i a b (writeThen a r v f) (writeThen b r v f) := by
  refine ⟨obs,?_,?_,?_,?_⟩
  · cases f <;> change a.pc + 4 = b.pc + 4 <;> rw [pc]
  · rw [reg]
    cases f <;> exact destinationsEqual a b r v
  · intro agree
    cases f with
    | some f => rfl
    | none =>
      rcases agree with same | fresh
      · exact same
      · have impossible := written fresh
        cases impossible
  · intro _
    cases f <;> exact ⟨rfl,rfl⟩

private theorem pairBranch (i : Instr) (a b : State) (x y : State)
    (obs : observe a i = observe b i) (pc : x.pc = y.pc)
    (zero : destination i = .xzr) (pstateA : x.pstate = a.pstate) (pstateB : y.pstate = b.pstate)
    (memA : x.mem = a.mem) (memB : y.mem = b.mem) (flag : setsFlags i = false) :
    PairEffect i a b x y := by
  refine ⟨obs,pc,?_,?_,fun _ => ⟨memA,memB⟩⟩
  · rw [zero]
    rfl
  · rintro (same | never)
    · exact pstateA.trans (same.trans pstateB.symm)
    · rw [flag] at never
      contradiction

private theorem sameReadReg (w : Width) (a b : State) (r : Reg)
    (equal : a.readReg64 r = b.readReg64 r) : a.readReg w r = b.readReg w r := by
  cases w
  · change ((a.readReg64 r).truncate 32).zeroExtend 64 = ((b.readReg64 r).truncate 32).zeroExtend 64
    rw [equal]
  · exact equal

private theorem pairStep (p : Program) (i : Instr) (a b : State)
    (scope : frameInstruction i = true) (loadShape : loadForm i = true) (notRet : ∀ r, i ≠ .ret r)
    (pc : a.pc = b.pc) (args : SameOperands i a b) (loaded : SameLoad i a b)
    (cond : needsFlags i = true → a.pstate = b.pstate)
    (liveA : (p.evalInst i a).status = .Running) (liveB : (p.evalInst i b).status = .Running) :
    PairEffect i a b (p.evalInst i a) (p.evalInst i b) := by
  cases i
  all_goals try (change false = true at scope; contradiction)
  case addSubImm w op rd rn imm shift =>
    cases w <;> try contradiction
    have same := args rn (by simp [operands])
    let x := a.readReg64 rn
    let y : Address := if shift then (imm.zeroExtend 64) <<< 12 else imm.zeroExtend 64
    let value := evalAddSub .W64 op x y none
    have aStep : p.evalInst (.addSubImm .W64 op rd rn imm shift) a = writeThen a rd value.1 value.2 := by
      cases op <;> rfl
    have bStep : p.evalInst (.addSubImm .W64 op rd rn imm shift) b =
        writeThen b rd value.1 value.2 := by
      calc
        _ = writeThen b rd (evalAddSub .W64 op (b.readReg64 rn) y none).1
            (evalAddSub .W64 op (b.readReg64 rn) y none).2 := by cases op <;> rfl
        _ = _ := by
          rw [← same]
    rw [aStep,bStep]
    apply pairWrite _ _ _ _ _ _ pc (by simp [observe,pc]) rfl
    cases op <;> intro set <;> first | contradiction | rfl
  case addSubShift w op rd rn rm shift amount =>
    cases w <;> try contradiction
    have left := args rn (by simp [operands])
    have right := args rm (by simp [operands])
    let value := evalAddSub .W64 op (a.readReg64 rn) (shiftVal .W64 (a.readReg64 rm) shift amount) none
    have aStep : p.evalInst (.addSubShift .W64 op rd rn rm shift amount) a =
        writeThen a rd value.1 value.2 := by
      cases op <;> rfl
    have bStep : p.evalInst (.addSubShift .W64 op rd rn rm shift amount) b =
        writeThen b rd value.1 value.2 := by
      calc
        _ = writeThen b rd (evalAddSub .W64 op (b.readReg64 rn)
        (shiftVal .W64 (b.readReg64 rm) shift amount) none).1
            (evalAddSub .W64 op (b.readReg64 rn) (shiftVal .W64 (b.readReg64 rm) shift amount) none).2 := by cases op <;> rfl
        _ = _ := by
          rw [← left, ← right]
    rw [aStep,bStep]
    apply pairWrite _ _ _ _ _ _ pc (by simp [observe,pc]) rfl
    cases op <;> intro set <;> first | contradiction | rfl
  case moveWide w op rd imm amount =>
    cases w <;> try contradiction
    cases op
    case MOVZ =>
      exact pairWrite _ _ _ rd _ none pc (by simp [observe,pc]) rfl (by intro h; contradiction)
    case MOVN =>
      exact pairWrite _ _ _ rd _ none pc (by simp [observe,pc]) rfl (by intro h; contradiction)
    case MOVK =>
      have same := args rd (by simp [operands])
      let shifted : Address := (imm.zeroExtend 64) <<< amount
      let clearMask : Address := ~~~(0xffff#64 <<< amount)
      change PairEffect _ a b
        (writeThen a rd ((a.readReg64 rd &&& clearMask) ||| shifted) none)
        (writeThen b rd ((b.readReg64 rd &&& clearMask) ||| shifted) none)
      rw [← same]
      exact pairWrite _ _ _ rd _ none pc (by simp [observe,pc]) rfl (by intro h; contradiction)
  case logicalImm w op rd rn mask =>
    cases w <;> cases op <;> try contradiction
    have same := args rn (by simp [operands])
    change PairEffect _ a b (writeThen a rd (a.readReg64 rn &&& mask) none)
      (writeThen b rd (b.readReg64 rn &&& mask) none)
    rw [← same]
    exact pairWrite _ _ _ rd _ none pc (by simp [observe,pc]) rfl (by intro h; contradiction)
  case logicalShift w op rd rn rm shift amount =>
    cases w <;> try contradiction
    have left := args rn (by simp [operands])
    have right := args rm (by simp [operands])
    let value := evalLogical .W64 op (a.readReg64 rn)
        (shiftVal .W64 (a.readReg64 rm) shift amount) a.pstate
    have aStep : p.evalInst (.logicalShift .W64 op rd rn rm shift amount) a =
        writeThen a rd value.1 value.2 := by
      cases op <;> rfl
    have bStep : p.evalInst (.logicalShift .W64 op rd rn rm shift amount) b =
        writeThen b rd value.1 value.2 := by
      calc
        _ = writeThen b rd (evalLogical .W64 op (b.readReg64 rn)
        (shiftVal .W64 (b.readReg64 rm) shift amount) b.pstate).1
            (evalLogical .W64 op (b.readReg64 rn) (shiftVal .W64 (b.readReg64 rm) shift amount) b.pstate).2 := by cases op <;> rfl
        _ = _ := by
          rw [← left, ← right]
          rfl
    rw [aStep,bStep]
    apply pairWrite _ _ _ _ _ _ pc (by simp [observe,pc]) rfl
    cases op <;> intro set <;> first | contradiction | rfl
  case bitfield w op rd rn immr imms =>
    cases w <;> cases op <;> try contradiction
    have old := args rd (List.mem_cons_self)
    have src := args rn (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    change PairEffect _ a b
      (writeThen a rd (evalBitfield .W64 .UBFM (a.readReg64 rd) (a.readReg64 rn) immr imms) none)
      (writeThen b rd (evalBitfield .W64 .UBFM (b.readReg64 rd) (b.readReg64 rn) immr imms) none)
    rw [← old, ← src]
    exact pairWrite _ _ _ rd _ none pc (by simp [observe,pc]) rfl (by intro h; contradiction)
  case dataProc3 w op rd rn rm ra =>
    cases w <;> cases op <;> try contradiction
    have left := args rn (by simp [operands])
    have right := args rm (by simp [operands])
    have addend := args ra (by simp [operands])
    change PairEffect _ a b
      (writeThen a rd (a.readReg64 ra + a.readReg64 rn * a.readReg64 rm) none)
      (writeThen b rd (b.readReg64 ra + b.readReg64 rn * b.readReg64 rm) none)
    rw [← left, ← right, ← addend]
    exact pairWrite _ _ _ rd _ none pc (by simp [observe,pc]) rfl (by intro h; contradiction)
  case bCond condCode off =>
    have same := cond rfl
    change PairEffect (.bCond condCode off) a b
      (if ConditionHolds condCode a.pstate then a.setPC (a.pc + off) else a.advancePC)
      (if ConditionHolds condCode b.pstate then b.setPC (b.pc + off) else b.advancePC)
    rw [← same]
    split
    all_goals refine pairBranch _ a b _ _ (by simp [observe,pc]) ?_ rfl rfl rfl rfl rfl rfl
    all_goals simp [State.setPC, State.advancePC,pc]
  case cbz w nz r off =>
    have same := sameReadReg w a b r (args r (by simp [operands]))
    let taken := if nz then (a.readReg w r == 0#64) != true else a.readReg w r == 0#64
    have aStep : p.evalInst (.cbz w nz r off) a =
      (if taken then a.setPC (a.pc + off) else a.advancePC) := rfl
    have bStep : p.evalInst (.cbz w nz r off) b =
      (if taken then b.setPC (b.pc + off) else b.advancePC) := by
      change (if (if nz then (b.readReg w r == 0#64) != true else b.readReg w r == 0#64) then _ else _) = _
      rw [← same]
    rw [aStep,bStep]
    by_cases branch : taken = true <;>
      first | rw [if_pos branch, if_pos branch] | rw [if_neg branch, if_neg branch]
    all_goals refine pairBranch _ a b _ _ (by simp [observe,pc]) ?_ rfl rfl rfl rfl rfl rfl
    all_goals simp [State.setPC, State.advancePC,pc]
  case ldr w sz signed rt addr =>
    cases w <;> cases sz <;> cases signed <;> cases addr <;> cases rt
    all_goals try (change false = true at scope; contradiction)
    all_goals try (change false = true at loadShape; contradiction)
    rename_i base off rd
    cases base
    all_goals try (change false = true at scope; contradiction)
    rename_i cursor
    let aAddr := a.readReg64 (.gpr cursor) + off
    let bAddr := b.readReg64 (.gpr cursor) + off
    have equalAddr : aAddr = bAddr := congrArg (· + off) (args _ (by simp [operands]))
    have eqLoad : a.mem.read64 aAddr = b.mem.read64 bAddr := loaded
    have step (s : State) (live : (p.evalInst
      (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr cursor) off)) s).status = .Running) :
        p.evalInst (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr cursor) off)) s =
          writeThen s (.gpr rd) (s.mem.read64 (s.readReg64 (.gpr cursor) + off)) none := by
      let address := s.readReg64 (.gpr cursor) + off
      change (if !s.mem.canRead address 8 then s.setStatus (.Exception "permission fault")
        else writeThen s (.gpr rd) (s.mem.read64 address) none) = _
      cases h : s.mem.canRead address 8
      · change (if !s.mem.canRead address 8 then s.setStatus (.Exception "permission fault")
            else writeThen s (.gpr rd) (s.mem.read64 address) none).status = .Running at live
        rw [h] at live
        contradiction
      · rfl
    rw [step a liveA, step b liveB]
    change PairEffect _ a b (writeThen a (.gpr rd) (a.mem.read64 aAddr) none)
      (writeThen b (.gpr rd) (b.mem.read64 bAddr) none)
    rw [eqLoad]
    apply pairWrite _ _ _ _ _ _ pc _ rfl (by intro h; contradiction)
    change ⟨a.pc,[⟨.fetch,a.pc,4⟩],[⟨.read,aAddr,8⟩],[]⟩ =
      (⟨b.pc,[⟨.fetch,b.pc,4⟩],[⟨.read,bAddr,8⟩],[]⟩ : Observation)
    rw [pc,equalAddr]
  case str sz rt addr =>
    cases sz <;> cases rt <;> cases addr
    all_goals try (change false = true at scope; contradiction)
    rename_i value base off
    cases base
    all_goals try (change false = true at scope; contradiction)
    rename_i cursor
    let aAddr := a.readReg64 (.gpr cursor) + off
    let bAddr := b.readReg64 (.gpr cursor) + off
    have equalAddr : aAddr = bAddr := congrArg (· + off) (args _ (by simp [operands]))
    have step (s : State) (live : (p.evalInst
      (.str .X64 (.gpr value) (.Offset (.gpr cursor) off)) s).status = .Running) :
        p.evalInst (.str .X64 (.gpr value) (.Offset (.gpr cursor) off)) s =
          (s.setMem (s.mem.write64 (s.readReg64 (.gpr cursor) + off) (s.readReg64 (.gpr value)))).advancePC := by
      let address := s.readReg64 (.gpr cursor) + off
      change (if !s.mem.canWrite address 8 then s.setStatus (.Exception "permission fault")
        else _).status = .Running at live
      change (if !s.mem.canWrite address 8 then s.setStatus (.Exception "permission fault")
        else _) = _
      cases h : s.mem.canWrite address 8
      · rw [h] at live
        contradiction
      · rfl
    rw [step a liveA, step b liveB]
    refine ⟨?_, ?_, rfl, ?_, ?_⟩
    · change ⟨a.pc,[⟨.fetch,a.pc,4⟩],[],[⟨.write,aAddr,8⟩]⟩ =
        (⟨b.pc,[⟨.fetch,b.pc,4⟩],[],[⟨.write,bAddr,8⟩]⟩ : Observation)
      rw [pc,equalAddr]
    · change a.pc + 4 = b.pc + 4
      rw [pc]
    · rintro (agree | impossible)
      · exact agree
      · contradiction
    · intro impossible
      contradiction
  case ret r =>
    exact (notRet r rfl).elim

private def MemoryAgreement (a b : State) : Prop :=
  (∀ off ∈ configOffsets,
    a.mem.read64 (configPtr a + BitVec.ofNat 64 off) =
      b.mem.read64 (configPtr b + BitVec.ofNat 64 off)) ∧
  (∀ off : Address, off = 0 ∨ off = 8 →
    a.mem.read64 (extentPtr a + off) = b.mem.read64 (extentPtr b + off))

private structure Low (k : Nat) (a b : State) : Prop where
  regs : ∀ r, regKnownAt k r = true → a.readReg64 r = b.readReg64 r
  flags : flagsKnown k = true → a.pstate = b.pstate
  memory : k < 78 → MemoryAgreement a b

private theorem publicReadyAt {k : Fin words.length} {i : Instr}
    (decoded : decode words[k.val] = some i) : publicReady k.val i = true := by
  have checked := List.all_eq_true.mp checkedPublicReady k (by simp)
  simpa only [decoded, Option.map_some, Option.getD_some] using checked

private theorem tracked {k : Nat} {r : Reg} (h : regKnownAt k r = true) :
    r ∈ trackedRegs := by
  cases r with
  | xzr => exact List.mem_cons_self
  | sp => contradiction
  | gpr n =>
    unfold regKnownAt at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [trackedRegs, List.mem_cons, List.not_mem_nil, or_false, Reg.gpr.injEq]
    rcases h with h | ⟨_, extra⟩
    · rcases h with (((eq | eq) | eq) | eq) <;> simp [eq]
    · rcases extra with (((((⟨eq,_⟩ | ⟨eq,_⟩) | ⟨eq,_⟩) | ⟨eq,_⟩) | ⟨eq,_⟩) | ⟨eq,_⟩) <;> simp [eq]

private theorem agreesOnLoad {k : Fin words.length} {i : Instr} {a b : State}
    (low : Low k.val a b) (decoded : decode words[k.val] = some i) (loadShape : loadForm i = true) :
    SameLoad i a b := by
  cases i
  all_goals try trivial
  case ldr w size sign reg mode =>
    cases w <;> cases size <;> cases sign <;> cases mode <;> cases reg
    all_goals try trivial
    all_goals try contradiction
    rename_i base off rd
    cases base
    all_goals try trivial
    rename_i r
    obtain ⟨early, port⟩ := readPortCheck decoded
    obtain ⟨cfg,ext⟩ := low.memory early
    rcases port with ⟨rfl,cfgOff⟩ | ⟨rfl,extOff⟩
    · have word := cfg off.toNat cfgOff
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at word
    · exact ext off extOff

private def bothSuccessors (k : Nat) (i : Instr) : Bool :=
  successorSafe k i (k + 1) && successorSafe k i (k + (branchOffset i).toNat / 4)

private theorem readySuccessors {k : Fin words.length} {i : Instr}
    (decoded : decode words[k.val] = some i) (ordinary : ∀ r, i ≠ .ret r) :
    bothSuccessors k.val i = true := by
  have ready := publicReadyAt decoded
  cases i <;> try (exfalso; exact ordinary _ rfl)
  all_goals
    unfold publicReady at ready
    simp only [Bool.and_eq_true] at ready
    simpa only [bothSuccessors, Bool.and_eq_true] using ready.2

private theorem getPairEffect {base : Address} {k : Fin words.length} {i : Instr} {a b : State}
    (low : Low k.val a b) (pc : a.pc = b.pc)
    (decoded : decode words[k.val] = some i) (ordinary : ∀ r, i ≠ .ret r)
    (liveA : ((program base).evalInst i a).status = .Running)
    (liveB : ((program base).evalInst i b).status = .Running) :
    PairEffect i a b ((program base).evalInst i a) ((program base).evalInst i b) := by
  have ready := publicReadyAt decoded
  simp only [publicReady, Bool.and_eq_true] at ready
  obtain ⟨⟨⟨⟨form,ops⟩,flags⟩,_⟩,_⟩ := ready
  have agreeArgs : SameOperands i a b := by
    intro r found
    exact low.regs r (List.all_eq_true.mp ops r found)
  have agreeFlags : needsFlags i = true → a.pstate = b.pstate := by
    intro reads
    rw [reads] at flags
    exact low.flags flags
  exact pairStep _ i a b (decodedFrame decoded) form ordinary pc agreeArgs
    (agreesOnLoad low decoded form) agreeFlags liveA liveB

private theorem lowNext {base : Address} {k j : Fin words.length} {i : Instr} {a b : State}
    (low : Low k.val a b)
    (decoded : decode words[k.val] = some i) (ordinary : ∀ r, i ≠ .ret r)
    (route : j.val = k.val + 1 ∨ j.val = k.val + (branchOffset i).toNat / 4)
    (paired : PairEffect i a b ((program base).evalInst i a) ((program base).evalInst i b)) :
    Low j.val ((program base).evalInst i a) ((program base).evalInst i b) := by
  have ready := publicReadyAt decoded
  have next := readySuccessors decoded ordinary
  rw [bothSuccessors, Bool.and_eq_true] at next
  have safe : successorSafe k.val i j.val = true := by
    rcases route with path | path
    · rw [path]
      exact next.1
    · rw [path]
      exact next.2
  rw [successorSafe, Bool.and_eq_true] at safe
  have frameA := ordinaryEffect (program base) i a (decodedFrame decoded) ordinary
  have frameB := ordinaryEffect (program base) i b (decodedFrame decoded) ordinary
  refine ⟨?_, ?_, ?_⟩
  · intro r known
    by_cases dst : r = destination i
    · subst r
      exact paired.destination
    have available := List.all_eq_true.mp safe.2 r (tracked known)
    simp only [known, decide_eq_false dst, Bool.not_true, Bool.false_or, Bool.or_false] at available
    exact (frameA.preserved r dst).trans ((low.regs r available).trans (frameB.preserved r dst).symm)
  · intro known
    have flags := safe.1
    rw [known] at flags
    change (flagsKnown k.val || setsFlags i) = true at flags
    rw [Bool.or_eq_true] at flags
    exact paired.flags (flags.elim (fun old => Or.inl (low.flags old)) Or.inr)
  · intro early
    have previous : k.val < 78 := by rcases route with step | branch <;> omega
    simp only [publicReady, Bool.and_eq_true] at ready
    have notStore := ready.1.2
    rw [if_pos previous] at notStore
    have ⟨memA,memB⟩ := paired.memory notStore
    have ⟨cfg,ext⟩ := portRegister previous decoded
    obtain ⟨configAgreement, extentAgreement⟩ := low.memory previous
    refine ⟨?_,?_⟩
    · intro off inside
      change ((program base).evalInst i a).mem.read64
        (((program base).evalInst i a).readReg64 (.gpr 0) + BitVec.ofNat 64 off) =
        ((program base).evalInst i b).mem.read64
          (((program base).evalInst i b).readReg64 (.gpr 0) + BitVec.ofNat 64 off)
      rw [memA,memB,frameA.preserved _ cfg,frameB.preserved _ cfg]
      exact configAgreement off inside
    · intro off inside
      change ((program base).evalInst i a).mem.read64 (((program base).evalInst i a).readReg64 (.gpr 1) + off) =
        ((program base).evalInst i b).mem.read64 (((program base).evalInst i b).readReg64 (.gpr 1) + off)
      rw [memA,memB,frameA.preserved _ ext,frameB.preserved _ ext]
      exact extentAgreement off inside

private inductive Relay (base : Address) : Fin words.length → State → List Observation → Prop where
  | ret {k s}
      (pc : s.pc = base + BitVec.ofNat 64 (4 * k.val))
      (running : s.status = .Running)
      (decoded : decode words[k.val] = some (.ret (.gpr 30))) :
      Relay base k s [observe s (.ret (.gpr 30))]
  | next {k j s i tail}
      (pc : s.pc = base + BitVec.ofNat 64 (4 * k.val))
      (running : s.status = .Running)
      (decoded : decode words[k.val] = some i)
      (ordinary : ∀ r, i ≠ .ret r)
      (rest : Relay base j ((program base).evalInst i s) tail) :
      Relay base k s (observe s i :: tail)

private theorem Relay.live {base k s trace} (run : Relay base k s trace) : s.status = .Running := by
  cases run with
  | ret _ running _ | next _ running _ _ _ => exact running

private theorem Relay.pcAt {base k s trace} (run : Relay base k s trace) :
    s.pc = base + BitVec.ofNat 64 (4 * k.val) := by
  cases run with
  | ret pc _ _ | next pc _ _ _ _ => exact pc

private theorem Relay.attach {base : Address} {s t : State} {xs ys} {j : Fin words.length}
    (pre : BeforeReturn (program base) s xs t) (tail : Relay base j t ys) :
    ∃ k, Relay base k s (xs ++ ys) := by
  induction pre with
  | nil => exact ⟨j,tail⟩
  | next running _ ordinary site _ ih =>
    obtain ⟨k,pc,decoded⟩ := site
    obtain ⟨l,rest⟩ := ih tail
    exact ⟨k, Relay.next pc running decoded ordinary rest⟩

private theorem Relay.scoped {base : Address} {s t : State} {trace} (run : Scoped base s trace t) :
    ∃ k, Relay base k s trace := by
  cases run with
  | returned first _ pc running decoded _ =>
    exact Relay.attach first (Relay.ret pc running decoded)

private theorem Relay.eqTrace {base : Address} {a b : State} {xs ys}
    {k : Fin words.length}
    (region : (Region.mk base armImage.length).Valid)
    (first : Relay base k a xs) (second : Relay base k b ys) (low : Low k.val a b) :
    xs = ys := by
  induction first generalizing b ys with
  | @ret k a pcA _ decodedA =>
    cases second with
    | ret pcB _ _ =>
      have same : a.pc = b.pc := pcA.trans pcB.symm
      simp only [observe, same]
    | next _ _ decodedB ordinaryB _ =>
      exact (ordinaryB _ (Option.some.inj (decodedB.symm.trans decodedA))).elim
  | @next k j a i tail pcA _ decodedA ordinaryA restA ih =>
    cases second with
    | ret _ _ decodedB =>
      exact (ordinaryA _ (Option.some.inj (decodedA.symm.trans decodedB))).elim
    | @next l q b other after pcB _ decodedB _ restB =>
      cases Option.some.inj (decodedA.symm.trans decodedB)
      have paired := getPairEffect low (pcA.trans pcB.symm) decodedA ordinaryA restA.live restB.live
      have nextPC : base + BitVec.ofNat 64 (4 * j.val) =
          base + BitVec.ofNat 64 (4 * q.val) :=
        restA.pcAt.symm.trans (paired.nextPC.trans restB.pcAt)
      have same : j = q := siteIndex region nextPC
      subst q
      have route := successorIndex (prog := program base) region pcA decodedA ordinaryA restA.live restA.pcAt
      have nextLow := lowNext low decodedA ordinaryA route paired
      rw [paired.seen, ih restB nextLow]

private theorem wordMapAccess {f g : Nat → Nat} {xs : List Nat}
    (same : xs.map f = xs.map g) (off : Nat) (member : off ∈ xs) : f off = g off := by
  induction xs with
  | nil => cases member
  | cons x rest ih =>
    have h := List.cons.inj same
    rcases List.mem_cons.mp member with rfl | inTail
    · exact h.1
    · exact ih h.2 inTail

private theorem initialRegisters {a b : State}
    (cfg : configPtr a = configPtr b) (ext : extentPtr a = extentPtr b)
    (out : outputPtr a = outputPtr b) (lr : a.readReg64 (.gpr 30) = b.readReg64 (.gpr 30)) :
    ∀ r, regKnownAt 0 r = true → a.readReg64 r = b.readReg64 r := by
  intro r ready
  cases r with
  | sp =>
    change false = true at ready
    cases ready
  | xzr => rfl
  | gpr n =>
    simp only [regKnownAt, show decide (1 ≤ (0 : Nat)) = false by decide,
      show decide (20 ≤ (0 : Nat)) = false by decide, show decide (25 ≤ (0 : Nat)) = false by decide,
      show decide (29 ≤ (0 : Nat)) = false by decide, show decide (40 ≤ (0 : Nat)) = false by decide,
      show decide (79 ≤ (0 : Nat)) = false by decide, Bool.and_false, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq] at ready
    rcases ready with (((rfl | rfl) | rfl) | rfl)
    · exact cfg
    · exact ext
    · exact out
    · exact lr

private theorem initialLow {os : OS} {load : Quic.Put24.Contract.Load os.profile} {a b : State}
    (same : key os load a = key os load b)
    (room : resultSize ≤ (key os load a).outputExtent)
    (sized : configPrefix ≤ (key os load a).configExtent) :
    Low 0 a b := by
  have cfg : configPtr a = configPtr b := congrArg Public.configBase same
  have ext : extentPtr a = extentPtr b := congrArg Public.extentBase same
  have out : outputPtr a = outputPtr b := congrArg Public.outputBase same
  have lr : a.readReg64 (.gpr 30) = b.readReg64 (.gpr 30) := congrArg Public.continuation same
  have sameCfg := congrArg Public.configExtent same
  have sameOut := congrArg Public.outputExtent same
  have rightSufficient : configPrefix ≤ (key os load b).configExtent ∧
      resultSize ≤ (key os load b).outputExtent := by
    rw [← sameCfg, ← sameOut]
    exact ⟨sized,room⟩
  have reveal (s : State) (inRoom : configPrefix ≤ (key os load s).configExtent)
      (outRoom : resultSize ≤ (key os load s).outputExtent) :
      (key os load s).configWords = configOffsets.map (readWord (byteAt s (configPtr s))) := by
    simp only [key, publicView] at inRoom outRoom ⊢
    rw [if_pos ⟨inRoom, outRoom⟩]
  have words := congrArg Public.configWords same
  rw [reveal a sized room, reveal b rightSufficient.1 rightSufficient.2] at words
  refine ⟨initialRegisters cfg ext out lr, ?_, ?_⟩
  · intro impossible
    change false = true at impossible
    cases impossible
  · intro _
    refine ⟨?_,?_⟩
    · intro off member
      have atPort := wordMapAccess words off member
      rw [readWord_at, readWord_at] at atPort
      exact BitVec.eq_of_toNat_eq atPort
    · intro off port
      rcases port with rfl | rfl
      · have wordsEqual : readWord (byteAt a (extentPtr a)) 0 =
            readWord (byteAt b (extentPtr b)) 0 := by
          simpa only [key, publicView] using sameCfg
        simp only [readWord_at] at wordsEqual
        exact BitVec.eq_of_toNat_eq wordsEqual
      · have wordsEqual : readWord (byteAt a (extentPtr a)) 8 =
            readWord (byteAt b (extentPtr b)) 8 := by
          simpa only [key, publicView] using sameOut
        simp only [readWord_at] at wordsEqual
        exact BitVec.eq_of_toNat_eq wordsEqual

theorem scopedTraceLong {os : OS} {load : Quic.Put24.Contract.Load os.profile}
    {a b finalA finalB : State} {xs ys}
    (entryA : Entry os load a) (entryB : Entry os load b)
    (same : key os load a = key os load b)
    (room : resultSize ≤ (key os load a).outputExtent)
    (sized : configPrefix ≤ (key os load a).configExtent)
    (first : Scoped load.actualEntry a xs finalA) (second : Scoped load.actualEntry b ys finalB) :
    xs = ys := by
  obtain ⟨k,runA⟩ := Relay.scoped first
  obtain ⟨j,runB⟩ := Relay.scoped second
  let zero : Fin words.length := ⟨0, by decide⟩
  have start (s : State) (e : Entry os load s) :
      s.pc = load.actualEntry + BitVec.ofNat 64 (4 * zero.val) := by
    rw [e.pc]
    exact (BitVec.add_zero _).symm
  have i0 : k = zero := siteIndex entryA.codeExtent (runA.pcAt.symm.trans (start a entryA))
  have j0 : j = zero := siteIndex entryA.codeExtent (runB.pcAt.symm.trans (start b entryB))
  subst k j
  exact Relay.eqTrace entryA.codeExtent runA runB (initialLow same room sized)

end Quic.Layout.ARM64
