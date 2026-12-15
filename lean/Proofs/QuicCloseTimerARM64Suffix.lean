import Expected.QuicCloseTimerARM64Suffix
import Proofs.QuicCloseTimerARM64Prefix

namespace Quic.CloseTimer.ARM64

open Arm64
open Quic.PTOPeriodUncapped (apart)
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

private theorem fetch1 (base : Word) (i : Nat) (hi : i < words.length)
    (s t : State) (instruction : Instr) (ev : Event)
    (pc : s.pc = addr base i) (alive : s.status = .Running)
    (image : HasImage base s.mem) (decoded : decode words[i] = some instruction)
    (observation : observe s instruction = ev) (step : (program base).evalInst instruction s = t) :
    Fetched (program base) s [ev] t := by
  obtain ⟨aligned, enabled, word⟩ := image ⟨i, hi⟩
  have inst : (program base).fetchMem s.mem s.pc = some instruction := by
    rw [pc]
    simp only [program, Program.fetchMem, aligned, enabled, word, decoded, Bool.not_true,
      if_false, ne_eq, not_true_eq_false]
    rfl
  rw [← step, ← observation]
  exact .next alive inst (.done _)

private theorem append {p : Program} {s u t : State} {a b : List Event}
    (first : Fetched p s a u) (last : Fetched p u b t) :
    Fetched p s (a ++ b) t := by
  induction first with
  | done => exact last
  | next live fetch _ ih => exact .next live fetch (ih last)

private theorem pcAdvance (base : Word) (n : Nat) (s : State) (h : s.pc = addr base n) :
    s.advancePC = s.setPC (addr base (n + 1)) := by
  simp [State.advancePC, State.setPC, addr, h, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem jump (base : Word) (i j : Nat) (s : State) (h : s.pc = addr base i)
    (d : Word) (hd : BitVec.ofNat 64 (4*i) + d = BitVec.ofNat 64 (4*j)) :
    s.setPC (s.pc + d) = s.setPC (addr base j) := by
  simp only [h, addr, BitVec.add_assoc, hd]

private theorem carry (a b : Word) :
    (AddWithCarry64 a b false).2.c = decide ((a+b).toNat < b.toNat) := by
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

private theorem addResult (a b : Word) : (AddWithCarry64 a b false).1 = a+b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  simp [BitVec.setWidth_add, BitVec.add_comm]

private theorem addZero (a : Word) :
    (AddWithCarry64 a 1 false).2.z = decide (a = -1) := by
  change (((AddWithCarry64 a 1 false).1) == 0) = _
  rw [addResult]
  have equivalent : a + 1 = 0 ↔ a = -1 := by constructor <;> intro h <;> bv_omega
  apply Bool.eq_iff_iff.mpr
  simpa using equivalent

private def setSum (s : State) (a b : Word) : State :=
  {s.writeReg64 (.gpr 9) (a + b) with pstate := (AddWithCarry64 a b false).2}

private theorem evalAdds (base : Word) (s : State) :
    (program base).evalInst (.addSubShift .W64 .ADDS (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) s =
      (setSum s (ptr s 9) (ptr s 10)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub,
    shiftVal, shift64, State.readReg, State.writeReg, State.setPState, setSum, ptr, addResult]

private theorem addsBranch (base : Word) (i : Nat) (route : i = 13 ∨ i = 15 ∨ i = 17)
    (s : State) (pc : s.pc = addr base i) (alive : s.status = .Running) (image : HasImage base s.mem) :
    let a := ptr s 9
    let b := ptr s 10
    let target := if (a+b).toNat < b.toNat then 21 else i + 2
    Fetched (program base) s (additionTrace base i) ((setSum s a b).setPC (addr base target)) := by
  intro a b target
  let t := (setSum s a b).setPC (addr base (i+1))
  have aStep : Fetched (program base) s [plain base i] t := by
    apply fetch1 base i (by change i < 30; omega) _ _
      (.addSubShift .W64 .ADDS (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0) _ pc alive image
    · rcases route with rfl | rfl | rfl <;> decide +kernel
    · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, plain, pc]
    · rw [evalAdds, pcAdvance _ _ _ (show (setSum s a b).pc = _ from pc)]
  let d : Word := BitVec.ofNat 64 (4 * (20 - i))
  have bStep : Fetched (program base) t [plain base (i+1)] ((setSum s a b).setPC (addr base target)) := by
    have lifetime : t.status = .Running := alive
    have loaded : HasImage base t.mem := image
    apply fetch1 base (i+1) (by change i+1 < 30; omega) _ _ (.bCond .CS d) _ rfl lifetime loaded
    · rcases route with rfl | rfl | rfl <;> decide +kernel
    · rfl
    · change (if ConditionHolds .CS t.pstate then t.setPC (t.pc + d) else t.advancePC) = _
      have pred : ConditionHolds .CS t.pstate = decide ((a+b).toNat < b.toNat) := carry a b
      rw [pred]
      unfold target
      by_cases h : (a+b).toNat < b.toNat
      · simp only [h, decide_true, if_true]
        rw [jump base (i+1) 21 _ rfl d (by rcases route with rfl | rfl | rfl <;> decide)]
        rfl
      · simp only [h, decide_false, if_false, Bool.false_eq_true]
        rw [pcAdvance base (i+1) _ rfl]
        rfl
  exact append aStep bStep


private def mathFrame (s : State) : State :=
  {s with pc := 0, regs := s.regs.write 9 0, pstate := PState.zero}

private theorem mathFrame_fields (h : mathFrame s = mathFrame t) :
    s.mem = t.mem ∧ s.status = t.status ∧ s.sp = t.sp ∧
      ∀ r : BitVec 5, r ≠ 9 → ptr s r = ptr t r := by
  have mem := congrArg State.mem h
  have status := congrArg State.status h
  have stack := congrArg State.sp h
  refine ⟨mem, status, stack, ?_⟩
  intro r different
  have eq := congrArg (fun u : State => ptr u r) h
  simpa [mathFrame, ptr, State.readReg64, RegFile.read, RegFile.write, if_neg (show r ≠ 9#5 from different)] using eq

private theorem clamp (base : Word) (s : State) (pc : s.pc = addr base 21)
    (alive : s.status = .Running) (image : HasImage base s.mem) :
    ∃ t, Fetched (program base) s [plain base 21] t ∧ t.pc = addr base 22 ∧
      ptr t 9 = BitVec.ofNat 64 lastFinite ∧ mathFrame s = mathFrame t := by
  let t := (s.writeReg64 (.gpr 9) (-2)).setPC (addr base 22)
  refine ⟨t, ?_, rfl, rfl, ?_⟩
  · apply fetch1 base 21 (by decide) _ _ (.moveWide .W64 .MOVN (.gpr 9) 1 0) _ pc alive image
    · decide +kernel
    · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, plain, pc]
    · change (s.writeReg64 (.gpr 9) (-2)).advancePC = _
      rw [pcAdvance base 21 _ (show (s.writeReg64 (.gpr 9) (-2)).pc = _ from pc)]
  · simp [mathFrame, t, State.setPC, State.writeReg64, RegFile.write]
    funext r; split <;> simp_all

private theorem sentinel (base : Word) (s : State) (pc : s.pc = addr base 19)
    (alive : s.status = .Running) (image : HasImage base s.mem) :
    ∃ t, Fetched (program base) s
        ([plain base 19, plain base 20] ++ (if ptr s 9 = -1 then [plain base 21] else [])) t ∧
        t.pc = addr base 22 ∧
        ptr t 9 = (if ptr s 9 = -1 then BitVec.ofNat 64 lastFinite else ptr s 9) ∧
        mathFrame s = mathFrame t := by
  let flags := (AddWithCarry64 (ptr s 9) 1 false).2
  let u := (s.setPState flags).setPC (addr base 20)
  have compare : Fetched (program base) s [plain base 19] u := by
    apply fetch1 base 19 (by decide) _ _ (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) _ pc alive image
    · decide +kernel
    · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, plain, pc]
    · change (s.setPState flags).advancePC = _
      rw [pcAdvance base 19 _ (show (s.setPState flags).pc = _ from pc)]
  have uFrame : mathFrame s = mathFrame u := rfl
  have predicate : ConditionHolds .NE u.pstate = !(decide (ptr s 9 = -1)) := by
    change (!flags.z) = _
    rw [show flags.z = _ from addZero _]
  by_cases h : ptr s 9 = -1
  · let v := u.setPC (addr base 21)
    have branch : Fetched (program base) u [plain base 20] v := by
      apply fetch1 base 20 (by decide) u _ (.bCond .NE 8) _ rfl alive image
      · decide +kernel
      · rfl
      · change (if ConditionHolds .NE u.pstate then u.setPC (u.pc + 8) else u.advancePC) = _
        rw [predicate, decide_eq_true h]
        exact pcAdvance base 20 _ rfl
    obtain ⟨t, clampStep, pc22, value, effect⟩ := clamp base v rfl alive image
    refine ⟨t, ?_, pc22, ?_, uFrame.trans effect⟩
    · simpa only [if_pos h] using append compare (append branch clampStep)
    · simpa only [if_pos h] using value
  · let v := u.setPC (addr base 22)
    have branch : Fetched (program base) u [plain base 20] v := by
      apply fetch1 base 20 (by decide) u _ (.bCond .NE 8) _ rfl alive image
      · decide +kernel
      · rfl
      · change (if ConditionHolds .NE u.pstate then u.setPC (u.pc + 8) else u.advancePC) = _
        rw [predicate, decide_eq_false h]
        change u.setPC (u.pc + 8) = v
        exact jump base 20 22 _ rfl 8 (by decide)
    refine ⟨v, ?_, rfl, ?_, uFrame⟩
    · simpa only [if_neg h, List.append_nil] using append compare branch
    · simp only [if_neg h]; rfl

private def checkedTrace (base : Word) (i : Nat) (a p : Word) : List Event :=
  if 19 ≤ i then [plain base 19, plain base 20] ++ (if a = -1 then [plain base 21] else [])
  else additionTrace base i ++
    match checkedAdd a p with
    | none => [plain base 21]
    | some sum => checkedTrace base (i + 2) sum p
termination_by 19 - i
decreasing_by omega

private def checkedValue (i : Nat) (a p : Word) : Word :=
  if 19 ≤ i then if a = -1 then BitVec.ofNat 64 lastFinite else a
  else match checkedAdd a p with
  | none => BitVec.ofNat 64 lastFinite
  | some sum => checkedValue (i + 2) sum p
termination_by 19 - i
decreasing_by omega

private theorem mathFrom (base : Word) (i : Nat) (route : i = 13 ∨ i = 15 ∨ i = 17 ∨ i = 19)
    (s : State) (pc : s.pc = addr base i) (alive : s.status = .Running) (image : HasImage base s.mem) :
    ∃ t, Fetched (program base) s (checkedTrace base i (ptr s 9) (ptr s 10)) t ∧
        t.pc = addr base 22 ∧ ptr t 9 = checkedValue i (ptr s 9) (ptr s 10) ∧ mathFrame s = mathFrame t := by
  have routeLT : i ≤ 19 := by omega
  by_cases endAt : i = 19
  · subst i
    rw [checkedTrace, checkedValue, if_pos (by decide : 19 ≤ 19), if_pos (by decide : 19 ≤ 19)]
    exact sentinel base s pc alive image
  · rw [checkedTrace, checkedValue, if_neg (by omega : ¬19 ≤ i), if_neg (by omega : ¬19 ≤ i)]
    have step := addsBranch base i (by omega) s pc alive image
    dsimp only at step
    by_cases overflow : (ptr s 9 + ptr s 10).toNat < (ptr s 10).toNat
    · simp only [overflow, if_true] at step
      simp only [checkedAdd, if_pos overflow]
      let u := (setSum s (ptr s 9) (ptr s 10)).setPC (addr base 21)
      have frame : mathFrame s = mathFrame u := by
        simp [mathFrame, u, setSum, State.setPC, State.writeReg64, RegFile.write]
        funext r; split <;> simp_all
      obtain ⟨t, rest, pc22, value, after⟩ := clamp base u rfl alive image
      exact ⟨t, append step rest, pc22, value, frame.trans after⟩
    · simp only [if_neg overflow] at step
      simp only [checkedAdd, if_neg overflow]
      let u := (setSum s (ptr s 9) (ptr s 10)).setPC (addr base (i + 2))
      have frame : mathFrame s = mathFrame u := by
        simp [mathFrame, u, setSum, State.setPC, State.writeReg64, RegFile.write]
        funext r; split <;> simp_all
      obtain ⟨t, rest, pc22, value, after⟩ := mathFrom base (i + 2) (by omega) u rfl alive image
      have accumulated : ptr u 9 = ptr s 9 + ptr s 10 := rfl
      have unchanged : ptr u 10 = ptr s 10 := rfl
      rw [accumulated, unchanged] at value rest
      exact ⟨t, append step rest, pc22, value, frame.trans after⟩
termination_by 19 - i
decreasing_by omega


private theorem checkedFrom13 (base : Word) (a p : Word) :
    checkedTrace base 13 a p = deadlineTrace base a (some p) ∧
    checkedValue 13 a p = checkedDeadline a (some p) := by
  unfold deadlineTrace checkedDeadline
  rw [checkedTrace, checkedValue, if_neg (by decide : ¬19 ≤ 13), if_neg (by decide : ¬19 ≤ 13)]
  cases h : checkedAdd a p with
  | none => simp [h]
  | some once =>
    change additionTrace base 13 ++ checkedTrace base 15 once p = _ ∧ checkedValue 15 once p = _
    rw [checkedTrace, checkedValue, if_neg (by decide : ¬19 ≤ 15), if_neg (by decide : ¬19 ≤ 15)]
    cases h' : checkedAdd once p with
    | none => simp [h, h']
    | some twice =>
      change additionTrace base 13 ++ (additionTrace base 15 ++ checkedTrace base 17 twice p) = _ ∧
        checkedValue 17 twice p = _
      rw [checkedTrace, checkedValue, if_neg (by decide : ¬19 ≤ 17), if_neg (by decide : ¬19 ≤ 17)]
      cases h'' : checkedAdd twice p with
      | none => simp [h, h', h'']
      | some thrice =>
        change additionTrace base 13 ++ (additionTrace base 15 ++
          (additionTrace base 17 ++ checkedTrace base 19 thrice p)) = _ ∧ checkedValue 19 thrice p = _
        rw [checkedTrace, checkedValue, if_pos (by decide : 19 ≤ 19), if_pos (by decide : 19 ≤ 19)]
        simp [h, h', h'']

private theorem framePin (entry : State) (offset : Nat) (h : offset = 0 ∨ offset = 8 ∨ offset = 16 ∨ offset = 24)
    (separated : apart (ptr entry 0) Quic.PTOPeriodUncapped.connectionSize (stackBase entry) 48) :
    (throughCallMemory entry).read64 (stackBase entry + BitVec.ofNat 64 offset) =
      if offset = 0 then ptr entry 29 else if offset = 8 then ptr entry 30
      else if offset = 16 then ptr entry 0 else ptr entry 1 := by
  have bounded : offset + 8 ≤ 32 := by omega
  have ptoSep : apart (stackBase entry + BitVec.ofNat 64 offset) 8 (stackBase entry + 40) 8 :=
    separateOffset _ (i := offset) (j := 40) (m := 8) (n := 8) (by omega) (by decide)
  have countSep : apart (stackBase entry + BitVec.ofNat 64 offset) 8 (ptr entry 0 + Quic.PTOPeriodUncapped.countOffset) 8 :=
    subApart (apartSymm separated) (i := offset) (j := 2296) (m := 8) (n := 8) (by omega) (by decide)
  have appSep : apart (stackBase entry + BitVec.ofNat 64 offset) 8 (stackBase entry + 32) 8 :=
    separateOffset _ bounded (by decide : 32 + 8 ≤ 2^64)
  let f := stackBase entry
  let m0 := entry.mem.write64 f (ptr entry 29)
  let m1 := m0.write64 (f + 8) (ptr entry 30)
  let m2 := m1.write64 (f + 16) (ptr entry 0)
  let m3 := m2.write64 (f + 24) (ptr entry 1)
  have saved : (prefixMemory entry).read64 (f + BitVec.ofNat 64 offset) =
      m3.read64 (f + BitVec.ofNat 64 offset) :=
    (write64_readOutside (m3.write64 (f+32) 2) _ _ _ countSep).trans
      (write64_readOutside m3 _ _ _ appSep)
  have output : (throughCallMemory entry).read64 (f + BitVec.ofNat 64 offset) =
      (prefixMemory entry).read64 (f + BitVec.ofNat 64 offset) := by
    unfold throughCallMemory
    split
    · rfl
    · exact write64_readOutside _ _ _ _ ptoSep
  have stable (i j : Nat) (hj : i + 8 ≤ j) (bound : j + 8 ≤ 2^64) (m : Memory) (v : Word) :
    (m.write64 (f + BitVec.ofNat 64 j) v).read64 (f + BitVec.ofNat 64 i) =
      m.read64 (f + BitVec.ofNat 64 i) := write64_readOutside _ _ _ _ (separateOffset _ hj bound)
  rw [output, saved]
  rcases h with rfl | rfl | rfl | rfl
  · simp only [if_true]
    have read0 : m0.read64 (f + BitVec.ofNat 64 0) = ptr entry 29 := by
      simp only [BitVec.add_zero]; exact word_roundtrip _ _ _
    exact (stable 0 24 (by decide) (by decide) m2 _).trans
      ((stable 0 16 (by decide) (by decide) m1 _).trans
        ((stable 0 8 (by decide) (by decide) m0 _).trans read0))
  · simp only [if_neg (by decide : ¬8 = 0), if_true]
    exact (stable 8 24 (by decide) (by decide) m2 _).trans
      ((stable 8 16 (by decide) (by decide) m1 _).trans (word_roundtrip _ _ _))
  · simp only [if_neg (by decide : ¬16 = 0), if_neg (by decide : ¬16 = 8), if_true]
    exact (stable 16 24 (by decide) (by decide) m2 _).trans (word_roundtrip _ _ _)
  · simp only [if_neg (by decide : ¬24 = 0), if_neg (by decide : ¬24 = 8), if_neg (by decide : ¬24 = 16)]
    exact word_roundtrip _ _ _

private theorem clockPin (base : Word) (s : State) (e : Entry base s) :
    (throughCallMemory s).read64 (ptr s 1) = snapshot s := by
  have h : ∀ store ∈ writes s 9, apart (ptr s 1) 8 store.1 8 :=
    frameSep s 9 e.clockStack (apartSymm e.connClock)
  have stable (m : Memory) (stores : List (Word × Word))
      (sep : ∀ store ∈ stores, apart (ptr s 1) 8 store.1 8) :
      (stores.foldl (fun mem (a, v) => mem.write64 a v) m).read64 (ptr s 1) =
        m.read64 (ptr s 1) := by
    induction stores generalizing m with
    | nil => rfl
    | cons head tail ih =>
      exact (ih _ (fun w hw => sep w (by simp [hw]))).trans
        (write64_readOutside _ _ _ _ (sep head (by simp)))
  have core : (prefixMemory s).read64 (ptr s 1) = snapshot s := stable s.mem (writes s 9) h
  unfold throughCallMemory
  split
  · exact core
  · apply Eq.trans _ core
    apply write64_readOutside
    simpa only [BitVec.add_zero] using subApart e.clockStack (i := 0) (j := 40)
      (m := 8) (n := 8) (by decide) (by decide)

private theorem continueImage (base : Word) (s : State) (e : Entry base s) :
    HasImage base (throughCallMemory s) := by
  have saved : HasImage base (prefixMemory s) :=
    frameImage s.mem (writes s 9) e.image (frameSep s 9 e.codeStack e.codeConn)
  unfold throughCallMemory
  split
  · exact saved
  · apply stableImage saved
    simpa only [BitVec.add_zero] using subApart e.codeStack (i := 0) (j := 40)
      (m := 4 * words.length) (n := 8) (by omega) (by decide)

private theorem continueRead (s : State) (a : Word) (h : s.mem.canRead a 8 = true) :
    (throughCallMemory s).canRead a 8 = true := by
  have saved : (prefixMemory s).canRead a 8 = true := frameRead s.mem (writes s 9) a 8 h
  unfold throughCallMemory
  split
  · exact saved
  · exact write64_canRead _ _ _ _ _ saved

private theorem continueWrite (s : State) (a : Word) (h : s.mem.canWrite a 8 = true) :
    (throughCallMemory s).canWrite a 8 = true := by
  have saved : (prefixMemory s).canWrite a 8 = true := (statePerm (writes s 9) s.mem a 8).trans h
  unfold throughCallMemory
  split
  · exact saved
  · exact (write64_canWrite _ _ _ _ _).trans saved


private theorem loadStack (base : Word) (i : Nat) (s : State) (dst : BitVec 5) (off : Word)
    (pc : s.pc = addr base i) (alive : s.status = .Running) (image : HasImage base s.mem)
    (allowed : s.mem.canRead (s.sp + off) 8 = true) (aligned : s.spAligned = true)
    (hi : i < words.length)
    (decodeOk : decode words[i] = some (.ldr .W64 .X64 false (.gpr dst) (.Offset .sp off))) :
    let next := (s.writeReg64 (.gpr dst) (s.mem.read64 (s.sp + off))).setPC (addr base (i+1))
    Fetched (program base) s [(addr base i, [(s.sp + off, 8)], [])] next := by
  dsimp only
  apply fetch1 base i hi _ _ (.ldr .W64 .X64 false (.gpr dst) (.Offset .sp off)) _ pc alive image decodeOk
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, pc]
  · have exec :
        (program base).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset .sp off)) s =
          (s.writeReg64 (.gpr dst) (s.mem.read64 (s.sp + off))).advancePC := by
      change (if !s.spAligned then _ else _) = _
      rw [aligned]
      change (if !(s.mem.canRead (s.sp + off) 8) then _ else _) = _
      rw [allowed]
      rfl
    rw [exec, pcAdvance base i _ (show (s.writeReg64 (.gpr dst) _).pc = _ from pc)]

private def ambient (s : State) : State := Quic.PTOPeriodUncapped.ARM64.ambient s

private theorem mathAmbient (h : mathFrame s = mathFrame t) : ambient s = ambient t := by
  have eq := congrArg ambient h
  exact eq

private theorem postResult (s : State) :
    (Quic.PTOPeriodUncapped.result (ptoInputs s) = (2, none)) ∨
      ∃ p, Quic.PTOPeriodUncapped.result (ptoInputs s) = (0, some p) := by
  unfold Quic.PTOPeriodUncapped.result Quic.PTOPeriodUncapped.period
  simp only [ptoInputs]
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

private theorem coreBranch (base : Word) (i : Nat) (s : State) (pc : s.pc = continuation base)
    (alive : s.status = .Running) (image : HasImage base s.mem)
    (dest : i = (if ptr s 0 = 0 then 10 else 21)) :
    Fetched (program base) s [plain base 9] (s.setPC (addr base i)) := by
  apply fetch1 base 9 (by decide) _ _ (.cbz .W64 true (.gpr 0) 48) _ pc alive image
  · decide +kernel
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, plain, pc, continuation]
  · by_cases zero : ptr s 0 = 0
    · rw [dest, if_pos zero]
      have x0 : s.readReg64 (.gpr 0#5) = 0#64 := zero
      simp [Program.evalInst, execInstWithSvc, State.readReg, x0]
      exact pcAdvance base 9 s pc
    · rw [dest, if_neg zero]
      have x0 : s.readReg64 (.gpr 0#5) ≠ 0#64 := zero
      simp [Program.evalInst, execInstWithSvc, State.readReg, x0]
      exact jump base 9 21 s pc 48 (by decide)

private def startTrace (base : Word) (entry : State) : List Event :=
  [plain base 9] ++
  (match postPeriod entry with
   | none => []
   | some _ => [(addr base 10, [(stackBase entry + 40, 8)], []),
                (addr base 11, [(stackBase entry + 24, 8)], []),
                (addr base 12, [(ptr entry 1, 8)], [])]) ++
  deadlineTrace base (snapshot entry) (postPeriod entry)

private theorem calculate (base : Word) (entry s : State) (e : Entry base entry)
    (pc : s.pc = continuation base) (sp : s.sp = stackBase entry)
    (alive : s.status = .Running) (status : ptr s 0 = (Quic.PTOPeriodUncapped.result (ptoInputs entry)).1)
    (mem : s.mem = throughCallMemory entry) :
    ∃ t, Fetched (program base) s (startTrace base entry) t ∧
      t.pc = addr base 22 ∧ t.mem = s.mem ∧ t.status = .Running ∧ t.sp = s.sp ∧
      ptr t 9 = checkedDeadline (snapshot entry) (postPeriod entry) ∧
      (∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat < 29 → ptr t r = ptr s r) ∧ ambient t = ambient s := by
  have code : HasImage base s.mem := mem ▸ continueImage base entry e
  rcases postResult entry with failure | ⟨p, success⟩
  · have result : postPeriod entry = none := congrArg Prod.snd failure
    have x0 : ptr s 0 = 2 := status.trans (congrArg Prod.fst failure)
    let u := s.setPC (addr base 21)
    have branch := coreBranch base 21 s pc alive code (by rw [x0]; decide)
    obtain ⟨t, capped, pc22, value, frame⟩ := clamp base u rfl alive code
    obtain ⟨m, live, stack, regs⟩ := mathFrame_fields frame
    refine ⟨t, ?_, pc22, m.symm, live.symm.trans alive, stack.symm, ?_, ?_, ?_⟩
    · simpa only [startTrace, result, deadlineTrace, List.append_nil] using append branch capped
    · simpa only [result, checkedDeadline, bind, Option.bind_none] using value
    · intro r hr _; exact (regs r (by intro eq; rw [eq] at hr; contradiction)).symm
    · exact (mathAmbient frame).symm
  · have result : postPeriod entry = some p := congrArg Prod.snd success
    have x0 : ptr s 0 = 0 := status.trans (congrArg Prod.fst success)
    let u := s.setPC (addr base 10)
    have branch := coreBranch base 10 s pc alive code (by rw [x0]; decide)
    have aligned : s.spAligned = true := by
      have eq := stackAligned entry e.alignedStack
      have value : s.sp &&& 15#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [sp, BitVec.toNat_and]
        change _ &&& (2^4 - 1) = _
        rw [Nat.and_two_pow_sub_one_eq_mod, eq]
        rfl
      simp [State.spAligned, value]
    have readFrame (i : Fin 6) : s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [mem, sp]
      exact continueRead entry _ (e.readStack i)
    have loadPTO := loadStack base 10 u 10 40 rfl alive code (readFrame ⟨5, by decide⟩) aligned (by decide) (by decide +kernel)
    have periodWord : u.mem.read64 (u.sp + 40) = p := by
      rw [show u.mem = s.mem from rfl, show u.sp = s.sp from rfl, mem, sp]
      unfold throughCallMemory
      rw [show (Quic.PTOPeriodUncapped.result (ptoInputs entry)).2 = some p from result]
      exact word_roundtrip _ _ _
    let v := (u.writeReg64 (.gpr 10) p).setPC (addr base 11)
    have fetchedPTO : Fetched (program base) u [(addr base 10, [(s.sp + 40, 8)], [])] v := by
      rw [periodWord] at loadPTO
      exact loadPTO
    have loadPointer := loadStack base 11 v 1 24 rfl alive code (readFrame ⟨3, by decide⟩) aligned (by decide) (by decide +kernel)
    have pointerWord : v.mem.read64 (v.sp + 24) = ptr entry 1 := by
      rw [show v.mem = s.mem from rfl, show v.sp = s.sp from rfl, mem, sp]
      exact framePin entry 24 (Or.inr (Or.inr (Or.inr rfl))) e.connStack
    let w := (v.writeReg64 .x1 (ptr entry 1)).setPC (addr base 12)
    have fetchedPointer : Fetched (program base) v [(addr base 11, [(s.sp + 24, 8)], [])] w := by
      rw [pointerWord] at loadPointer
      exact loadPointer
    let z := (w.writeReg64 (.gpr 9) (snapshot entry)).setPC (addr base 13)
    have fetchedClock : Fetched (program base) w [(addr base 12, [(ptr entry 1, 8)], [])] z := by
      apply fetch1 base 12 (by decide) w _ (.ldr .W64 .X64 false (.gpr 9) (.Offset .x1 0)) _ rfl alive code
      · decide +kernel
      · change (addr base 12, [(ptr entry 1 + 0#64, 8)], []) = _
        rw [BitVec.add_zero]
      · have read : w.mem.canRead (ptr entry 1) 8 = true := mem ▸ continueRead entry _ e.readClock
        have execute :
            (program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset .x1 0)) w =
              (w.writeReg64 (.gpr 9) (w.mem.read64 (ptr entry 1))).advancePC := by
          change (if !(w.mem.canRead (ptr entry 1 + 0#64) 8) then _ else _) = _
          rw [BitVec.add_zero, read]
          change (w.writeReg64 (.gpr 9) (w.mem.read64 (ptr entry 1 + 0#64))).advancePC = _
          rw [BitVec.add_zero]
        rw [execute, show w.mem = s.mem from rfl, mem, clockPin base entry e]
        exact pcAdvance base 12 _ rfl
    obtain ⟨t, math, pc22, finalValue, frame⟩ := mathFrom base 13 (Or.inl rfl) z rfl alive code
    have values := checkedFrom13 base (snapshot entry) p
    have zx9 : ptr z 9 = snapshot entry := rfl
    have zx10 : ptr z 10 = p := rfl
    rw [zx9, zx10, values.1] at math
    rw [zx9, zx10, values.2] at finalValue
    obtain ⟨m, live, stack, regs⟩ := mathFrame_fields frame
    refine ⟨t, ?_, pc22, m.symm, live.symm.trans alive, stack.symm, ?_, ?_, ?_⟩
    · simpa only [startTrace, result, ← sp, List.cons_append, List.nil_append] using
        append branch (append fetchedPTO (append fetchedPointer (append fetchedClock math)))
    · simpa only [result] using finalValue
    · intro r h j
      have different : r ≠ 9 := by intro eq; rw [eq] at h; contradiction
      rw [← regs r different]
      simp [z, w, v, u, ptr, State.readReg64, State.setPC, State.writeReg64, RegFile.read, RegFile.write]
      have boundaries : r ≠ 1#5 ∧ r ≠ 9#5 ∧ r ≠ 10#5 := by
        refine ⟨?_, different, ?_⟩ <;> intro eq <;> subst r <;> exact (by decide : ¬18 ≤ _) h
      simp only [boundaries.1, boundaries.2.1, boundaries.2.2, if_false]
    · exact (mathAmbient frame).symm


private def finishTrace (base : Word) (entry : State) : List Event :=
  let f := stackBase entry
  let conn := ptr entry 0
  [(addr base 22, [(f + 16, 8)], []), (addr base 23, [], [(conn + closeOffset, 8)]),
   plain base 24, (addr base 25, [], [(conn + lossOffset, 8)]),
   (addr base 26, [], [(conn + pingOffset, 8)]), plain base 27,
   (addr base 28, [(f, 16)], []), plain base 29]

private theorem storeReg (base : Word) (i : Nat) (s : State) (src : BitVec 5) (off : Word)
    (pc : s.pc = addr base i) (alive : s.status = .Running) (image : HasImage base s.mem)
    (allowed : s.mem.canWrite (ptr s 1 + off) 8 = true)
    (hi : i < words.length)
    (decodeOk : decode words[i] = some (.str .X64 (.gpr src) (.Offset .x1 off))) :
    let next := (s.setMem (s.mem.write64 (ptr s 1 + off) (ptr s src))).setPC (addr base (i+1))
    Fetched (program base) s [(addr base i, [], [(ptr s 1 + off, 8)])] next := by
  dsimp only
  apply fetch1 base i hi _ _ (.str .X64 (.gpr src) (.Offset .x1 off)) _ pc alive image decodeOk
  · simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, pc]
  · have exec :
        (program base).evalInst (.str .X64 (.gpr src) (.Offset .x1 off)) s =
          (s.setMem (s.mem.write64 (ptr s 1 + off) (ptr s src))).advancePC := by
      change (if !(s.mem.canWrite (ptr s 1 + off) 8) then _ else _) = _
      rw [allowed]
      rfl
    rw [exec, pcAdvance base i _ (show (s.setMem (s.mem.write64 (ptr s 1 + off) (ptr s src))).pc = _ from pc)]

private theorem finish (base : Word) (entry s : State) (e : Entry base entry)
    (pc : s.pc = addr base 22) (sp : s.sp = stackBase entry)
    (alive : s.status = .Running) (deadline : ptr s 9 = checkedDeadline (snapshot entry) (postPeriod entry))
    (mem : s.mem = throughCallMemory entry) :
    ∃ t, Fetched (program base) s (finishTrace base entry) t ∧
      t.pc = ptr entry 30 ∧ t.sp = entry.sp ∧ t.status = .Running ∧
      ptr t 0 = 0 ∧ ptr t 29 = ptr entry 29 ∧ ptr t 30 = ptr entry 30 ∧
      (∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat < 29 → ptr t r = ptr s r) ∧
      (ambient t).writeReg64 .sp s.sp = ambient s ∧ t.mem = finalMemory entry := by
  let f := stackBase entry
  let conn := ptr entry 0
  let dt := checkedDeadline (snapshot entry) (postPeriod entry)
  have aligned : s.spAligned = true := by
    have eq := stackAligned entry e.alignedStack
    have value : s.sp &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [sp, BitVec.toNat_and]
      change _ &&& (2^4 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, eq]
      rfl
    simp [State.spAligned, value]
  have code : HasImage base s.mem := mem ▸ continueImage base entry e
  have connReadable : s.mem.canRead (s.sp + 16) 8 = true := by
    rw [mem, sp]
    exact continueRead entry _ (e.readStack ⟨2, by decide⟩)
  have load := loadStack base 22 s 1 16 pc alive code connReadable aligned (by decide) (by decide +kernel)
  have connPin : s.mem.read64 (s.sp + 16) = conn := by
    rw [mem, sp]
    exact framePin entry 16 (Or.inr (Or.inr (Or.inl rfl))) e.connStack
  let u := (s.writeReg64 .x1 conn).setPC (addr base 23)
  have fetch22 : Fetched (program base) s [(addr base 22, [(s.sp + 16, 8)], [])] u := by
    rw [connPin] at load
    exact load
  let mc := s.mem.write64 (conn + closeOffset) dt
  let v := (u.setMem mc).setPC (addr base 24)
  have writeClose : u.mem.canWrite (ptr u 1 + closeOffset) 8 = true := mem ▸ continueWrite entry _ e.writeClose
  have fetch23 : Fetched (program base) u [(addr base 23, [], [(conn + closeOffset, 8)])] v := by
    have step := storeReg base 23 u 9 closeOffset rfl alive code writeClose (by decide) (by decide +kernel)
    rw [show ptr u 9 = dt from deadline] at step
    exact step
  have stable (off : Nat) (h : off + 8 ≤ Quic.PTOPeriodUncapped.connectionSize) :
      apart base (4 * words.length) (conn + BitVec.ofNat 64 off) 8 := by
    simpa only [BitVec.add_zero] using subApart e.codeConn (i := 0) (j := off)
      (m := 4 * words.length) (n := 8) (by omega) h
  have codeC : HasImage base v.mem := stableImage code (stable 2336 (by decide))
  let w := (v.writeReg64 (.gpr 9) (-1)).setPC (addr base 25)
  have fetch24 : Fetched (program base) v [plain base 24] w := by
    apply fetch1 base 24 (by decide) v _ (.moveWide .W64 .MOVN (.gpr 9) 0 0) _ rfl alive codeC
    · decide +kernel
    · rfl
    · exact pcAdvance base 24 _ rfl
  let ml := mc.write64 (conn + lossOffset) (-1)
  let x := (w.setMem ml).setPC (addr base 26)
  have writeLoss : w.mem.canWrite (ptr w 1 + lossOffset) 8 = true :=
    (write64_canWrite _ _ _ _ _).trans (mem ▸ continueWrite entry _ e.writeLoss)
  have fetch25 : Fetched (program base) w [(addr base 25, [], [(conn + lossOffset, 8)])] x :=
    storeReg base 25 w 9 lossOffset rfl alive codeC writeLoss (by decide) (by decide +kernel)
  have codeL : HasImage base x.mem := stableImage codeC (stable 2304 (by decide))
  let mp := ml.write64 (conn + pingOffset) (-1)
  let y := (x.setMem mp).setPC (addr base 27)
  have writePing : x.mem.canWrite (ptr x 1 + pingOffset) 8 = true :=
    (write64_canWrite _ _ _ _ _).trans
      ((write64_canWrite _ _ _ _ _).trans (mem ▸ continueWrite entry _ e.writePing))
  have fetch26 : Fetched (program base) x [(addr base 26, [], [(conn + pingOffset, 8)])] y :=
    storeReg base 26 x 9 pingOffset rfl alive codeL writePing (by decide) (by decide +kernel)
  have codeP : HasImage base mp := stableImage codeL (stable 2344 (by decide))
  let z := (y.writeReg64 .x0 0).setPC (addr base 28)
  have fetch27 : Fetched (program base) y [plain base 27] z := by
    apply fetch1 base 27 (by decide) y _ (.moveWide .W64 .MOVZ .x0 0 0) _ rfl alive codeP
    · decide +kernel
    · rfl
    · exact pcAdvance base 27 _ rfl
  have savedReads (i : Fin 6) : z.mem.canRead (z.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change mp.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [sp]
    apply write64_canRead
    apply write64_canRead
    apply write64_canRead
    rw [mem]
    exact continueRead entry _ (e.readStack i)
  have savedValue (j : Nat) (hj : j = 0 ∨ j = 8) :
      mp.read64 (f + BitVec.ofNat 64 j) = if j = 0 then ptr entry 29 else ptr entry 30 := by
    have sep (off : Nat) (bound : off + 8 ≤ Quic.PTOPeriodUncapped.connectionSize) :
        apart (f + BitVec.ofNat 64 j) 8 (conn + BitVec.ofNat 64 off) 8 :=
      subApart (apartSymm e.connStack) (i := j) (j := off) (m := 8) (n := 8) (by omega) bound
    exact (write64_readOutside ml _ _ _ (sep 2344 (by decide))).trans
      ((write64_readOutside mc _ _ _ (sep 2304 (by decide))).trans
        ((write64_readOutside s.mem _ _ _ (sep 2336 (by decide))).trans (by
          rw [mem]
          rcases hj with rfl | rfl
          · exact framePin entry 0 (Or.inl rfl) e.connStack
          · exact framePin entry 8 (Or.inr (Or.inl rfl)) e.connStack)))
  have savedFP : z.mem.read64 z.sp = ptr entry 29 := by
    have value := savedValue 0 (Or.inl rfl)
    simpa only [show z.mem = mp from rfl, show z.sp = s.sp from rfl, sp, BitVec.add_zero, if_pos rfl] using value
  have savedLR : z.mem.read64 (z.sp + 8) = ptr entry 30 := by
    exact (show z.sp = f from sp) ▸ (savedValue 8 (Or.inr rfl))
  have restoredSp : z.sp + 48 = entry.sp := by
    change s.sp + 48 = entry.sp
    rw [sp]
    unfold stackBase
    bv_omega
  let zz := (((z.writeReg64 .sp entry.sp).writeReg64 (.gpr 29) (ptr entry 29)).writeReg64 .lr (ptr entry 30)).setPC (addr base 29)
  have fetch28 : Fetched (program base) z [(addr base 28, [(f, 16)], [])] zz := by
    apply fetch1 base 28 (by decide) z _ (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 48)) _ rfl alive codeP
    · decide +kernel
    · change (addr base 28, [(z.sp, 16)], []) = _
      rw [show z.sp = f from sp]
    · have run :
          (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 48)) z =
          (((z.writeReg64 .sp (z.sp + 48)).writeReg64 (.gpr 29) (z.mem.read64 z.sp))
            |>.writeReg64 .lr (z.mem.read64 (z.sp + 8))).advancePC := by
        change (if !z.spAligned then _ else _) = _
        rw [show z.spAligned = true from aligned]
        change (if !(z.mem.canRead z.sp 8 && z.mem.canRead (z.sp + 8) 8) then _ else _) = _
        have lo : z.mem.canRead z.sp 8 = true := by
          have readable : z.mem.canRead (z.sp + 0#64) 8 = true := savedReads ⟨0, by decide⟩
          rwa [BitVec.add_zero] at readable
        have hi : z.mem.canRead (z.sp + 8) 8 = true := savedReads ⟨1, by decide⟩
        rw [lo, hi]
        rfl
      rw [run, restoredSp, savedFP, savedLR]
      exact pcAdvance base 28 _ rfl
  let t := zz.setPC (ptr entry 30)
  have fetch29 : Fetched (program base) zz [plain base 29] t := by
    apply fetch1 base 29 (by decide) zz _ (.ret .lr) _ rfl alive codeP
    · decide +kernel
    · rfl
    · rfl
  refine ⟨t, ?_, rfl, rfl, alive, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · simpa only [finishTrace, sp, List.cons_append, List.nil_append] using
      append fetch22 (append fetch23 (append fetch24 (append fetch25
        (append fetch26 (append fetch27 (append fetch28 fetch29))))))
  · intro r low high
    have disjoint : r ≠ 0#5 ∧ r ≠ 1#5 ∧ r ≠ 9#5 ∧ r ≠ 29#5 ∧ r ≠ 30#5 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro eq; subst r; exact (by decide : ¬18 ≤ _) low
      · intro eq; subst r; exact (by decide : ¬18 ≤ _) low
      · intro eq; subst r; exact (by decide : ¬18 ≤ _) low
      · intro eq; subst r; exact (by decide : ¬_ < 29) high
      · intro eq; subst r; exact (by decide : ¬_ < 29) high
    simp [t, zz, z, y, x, w, v, u, ptr, State.readReg64, State.setPC, State.setMem, State.writeReg64,
      RegFile.read, RegFile.write, disjoint.1, disjoint.2.1, disjoint.2.2.1, disjoint.2.2.2.1, disjoint.2.2.2.2]
  · change mp = finalMemory entry
    unfold mp ml mc finalMemory
    rw [mem]

theorem suffix_equal : SuffixExpected := by
  intro base entry ret e pc sp status result mem
  obtain ⟨mid, trace1, midPC, midMem, midStatus, midSp, deadline, midRegs, midAmbient⟩ :=
    calculate base entry ret e pc sp status result mem
  obtain ⟨final, trace2, returnPC, returnSP, alive, status0, fp, lr, returnRegs, returnAmbient, memory⟩ :=
    finish base entry mid e midPC (midSp.trans sp) midStatus deadline (midMem.trans mem)
  refine ⟨final, append trace1 trace2, returnPC, returnSP, alive, status0, fp, lr,
    (fun r low high => (returnRegs r low high).trans (midRegs r low high)), ?_, memory, ?_⟩
  · change (ambient final).writeReg64 .sp ret.sp = ambient ret
    rw [← midSp, returnAmbient, midAmbient]
  · unfold suffixTrace deadlineTrace
    split
    · simp
    · split
      · simp [additionTrace]
      · split
        · simp [additionTrace]
        · split
          · simp [additionTrace]
          · split <;> simp [additionTrace]

end Quic.CloseTimer.ARM64
