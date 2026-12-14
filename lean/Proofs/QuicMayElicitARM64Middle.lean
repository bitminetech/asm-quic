import Expected.QuicMayElicitARM64Middle
import Proofs.QuicMayElicit
import Proofs.QuicMayElicitARM64Epilogue

namespace Quic.MayElicit.ARM64Frame

open Arm64
open Quic.RingFree.ARM64 (CountedSteps)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private def middle : List Instr :=
  [.ldp .W64 false .x0 .x1 (.Offset .sp 16),
   .ldp .W64 false (.gpr 2) (.gpr 3) (.Offset .sp 32),
   .ldr .W64 .X64 false (.gpr 4) (.Offset .sp 48),
   .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .x1 0),
   .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 2) 0),
   .ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 3) 0),
   .addSubImm .W64 .SUBS .xzr (.gpr 10) 6 false,
   .condSelect .W64 .CSINC (.gpr 10) .xzr .xzr .CS,
   .addSubImm .W64 .SUBS .xzr (.gpr 12) 0 false,
   .condSelect .W64 .CSINC (.gpr 12) .xzr .xzr .NE,
   .logicalShift .W64 .ORR (.gpr 10) (.gpr 10) (.gpr 12) .LSL 0,
   .logicalImm .W64 .ANDS .xzr (.gpr 9) 2,
   .condSelect .W64 .CSINC (.gpr 9) .xzr .xzr .EQ,
   .logicalImm .W64 .ANDS .xzr (.gpr 11) 8,
   .condSelect .W64 .CSINC (.gpr 11) .xzr .xzr .EQ,
   .logicalShift .W64 .ORR (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0,
   .ldr .W64 .X64 false (.gpr 11) (.Offset .x0 0x8b0),
   .ldr .W64 .X64 false (.gpr 12) (.Offset .x0 0x8b8),
   .addSubImm .W64 .ADDS (.gpr 11) (.gpr 11) 1200 false,
   .condSelect .W64 .CSINC (.gpr 13) .xzr .xzr .CS,
   .addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 12) .LSL 0,
   .condSelect .W64 .CSINC (.gpr 11) .xzr .xzr .HI,
   .logicalShift .W64 .AND (.gpr 11) (.gpr 11) (.gpr 13) .LSL 0,
   .logicalShift .W64 .ORR (.gpr 9) (.gpr 9) (.gpr 11) .LSL 0,
   .logicalShift .W64 .AND (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0]

private theorem decoded : (words.drop 7 |>.take 25).map decode = middle.map some := by
  decide +kernel

private theorem retire {base : Word} {s t u : State} (e : Resume base s) (i : Fin 25)
    (running : t.status = .Running) (mem : t.mem = s.mem)
    (pc : t.pc = base + BitVec.ofNat 64 (28 + 4 * i.val))
    (effect : (program base).evalInst middle[i.val]! t = u) :
    Retired base middle[i.val]! t u := by
  have dec : decode words[7 + i.val]! = some middle[i.val]! := by
    have h := congrArg (fun l : List (Option Instr) => l[i.val]?) decoded
    dsimp only at h
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt i.isLt, List.getElem?_drop,
      List.getElem?_eq_getElem (show 7 + i.val < words.length by change 7 + i.val < 38; omega),
      List.getElem?_eq_getElem (show i.val < middle.length from i.isLt)] at h
    simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem
      (show 7 + i.val < words.length by change 7 + i.val < 38; omega),
      List.getElem?_eq_getElem (show i.val < middle.length from i.isLt), Option.getD_some] using Option.some.inj h
  obtain ⟨aligned, exec, image⟩ := e.image i
  rw [← effect]
  refine (fun f => ⟨Step.exec running f, f⟩) ?_
  rw [pc, mem]
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simpa only [Bool.false_eq_true, if_false, aligned, exec, Bool.not_true, image, ne_eq,
    not_true_eq_false] using dec

private def compareFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

private theorem compareCarry (a b : Word) : (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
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

private theorem compareZero (a b : Word) : (compareFlags a b).z = decide (a.toNat = b.toNat) := by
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

private def cset (b : Bool) : Word := if b then 0 else 1

private def total (f : Word) := AddWithCarry64 f 1200 false

private theorem totalValue (f : Word) : (total f).1 = f + 1200 := by
  simp [total, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem totalCarry (f : Word) : (total f).2.c = decide (2^64 ≤ f.toNat + 1200) := by
  let sum : BitVec 65 := 0#65 + ((1200#64).setWidth 65 + f.setWidth 65)
  change sum.msb = _
  rw [BitVec.msb_eq_decide]
  have bound := f.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private def testFlags (v mask : Word) (old : PState) : PState :=
  (evalLogical .W64 .ANDS v mask old).2.getD old

private def fits (f w : Word) : Word :=
  cset (ConditionHolds .HI (compareFlags (total f).1 w)) &&& cset (total f).2.c

private theorem fits_eq (f w : Word) : fits f w = flagWord (flagsWindow f w) := by
  simp only [fits, ConditionHolds, compareCarry, compareZero, totalValue, totalCarry, flagsWindow,
    BitVec.ule, cset, flagWord]
  by_cases carry : 2^64 ≤ f.toNat + 1200
  · simp [carry]
  simp [carry]
  split <;> split <;> first | rfl | omega

private def roomForRef (x : Input) : Word :=
  cset (compareFlags x.referenceCount.toBitVec 6).c |||
    cset (!(compareFlags x.needsReference.toBitVec 0).z)

private theorem room_eq (x : Input) :
    roomForRef x = flagWord (x.referenceCount.toBitVec.ult 6) |||
      flagWord (x.needsReference.toBitVec == 0) := by
  simp only [roomForRef, compareCarry, compareZero, cset, flagWord, BitVec.ult]
  by_cases h : x.referenceCount.toNat < 6
  · simp [h, Nat.not_le_of_gt h, BitVec.toNat_eq]
  · simp [h, Nat.le_of_not_gt h, BitVec.toNat_eq]

private def bypass (x : Input) : Word :=
  cset (x.packetFlags.toBitVec &&& 2 == 0) ||| cset (x.spaceFlags.toBitVec &&& 8 == 0)

private theorem bypass_eq (x : Input) :
    bypass x = flagWord ((x.packetFlags.toBitVec &&& 2#64) != 0) |||
      flagWord ((x.spaceFlags.toBitVec &&& 8#64) != 0) := by
  simp [bypass, cset, flagWord]

private def admission (x : Input) : Word :=
  (bypass x ||| fits x.inFlight.toBitVec x.congestionWindow.toBitVec) &&& roomForRef x

private theorem result (x : Input) (ring : Word) (h : RingCutpoint x ring) :
    admission x &&& ring = (decisionWord x).toBitVec := by
  rw [admission, fits_eq, room_eq, bypass_eq]
  exact arm_dataflow x ring h

private def q1 (s : State) : State :=
  ((s.writeReg64 (.gpr 0) (saved s 16)).writeReg64 (.gpr 1) (saved s 24)).advancePC

private def q2 (s : State) : State :=
  (((q1 s).writeReg64 (.gpr 2) (saved s 32)).writeReg64 (.gpr 3) (saved s 40)).advancePC

private def q3 (s : State) : State :=
  ((q2 s).writeReg64 (.gpr 4) (saved s 48)).advancePC

private def q4 (s : State) : State :=
  (((q3 s).writeReg64 (.gpr 9) (resumeInput s).packetFlags.toBitVec).writeReg64 (.gpr 10)
    (resumeInput s).referenceCount.toBitVec).advancePC

private def q5 (s : State) : State :=
  ((q4 s).writeReg64 (.gpr 11) ((resumeInput s).spaceFlags.toBitVec)).advancePC

private def q6 (s : State) : State :=
  ((q5 s).writeReg64 (.gpr 12) ((resumeInput s).needsReference.toBitVec)).advancePC

private def q7 (s : State) : State :=
  ((q6 s).setPState (compareFlags (resumeInput s).referenceCount.toBitVec 6)).advancePC

private def q8 (s : State) : State :=
  ((q7 s).writeReg64 (.gpr 10) (cset (q7 s).pstate.c)).advancePC

private def q9 (s : State) : State :=
  ((q8 s).setPState (compareFlags (resumeInput s).needsReference.toBitVec 0)).advancePC

private def q10 (s : State) : State :=
  ((q9 s).writeReg64 (.gpr 12) (cset (!(q9 s).pstate.z))).advancePC

private def q11 (s : State) : State :=
  ((q10 s).writeReg64 (.gpr 10) (roomForRef (resumeInput s))).advancePC

private def q12 (s : State) : State :=
  ((q11 s).setPState (testFlags (resumeInput s).packetFlags.toBitVec 2 (q11 s).pstate)).advancePC

private def q13 (s : State) : State :=
  ((q12 s).writeReg64 (.gpr 9) (cset (q12 s).pstate.z)).advancePC

private def q14 (s : State) : State :=
  ((q13 s).setPState (testFlags (resumeInput s).spaceFlags.toBitVec 8 (q13 s).pstate)).advancePC

private def q15 (s : State) : State :=
  ((q14 s).writeReg64 (.gpr 11) (cset (q14 s).pstate.z)).advancePC

private def q16 (s : State) : State :=
  ((q15 s).writeReg64 (.gpr 9) (bypass (resumeInput s))).advancePC

private def q17 (s : State) : State :=
  ((q16 s).writeReg64 (.gpr 11) ((resumeInput s).inFlight.toBitVec)).advancePC

private def q18 (s : State) : State :=
  ((q17 s).writeReg64 (.gpr 12) ((resumeInput s).congestionWindow.toBitVec)).advancePC

private def q19 (s : State) : State :=
  (((q18 s).writeReg64 (.gpr 11) (total (resumeInput s).inFlight.toBitVec).1).setPState
    (total (resumeInput s).inFlight.toBitVec).2).advancePC

private def q20 (s : State) : State :=
  ((q19 s).writeReg64 (.gpr 13) (cset (q19 s).pstate.c)).advancePC

private def q21 (s : State) : State :=
  ((q20 s).setPState (compareFlags (total (resumeInput s).inFlight.toBitVec).1 (resumeInput s).congestionWindow.toBitVec)).advancePC

private def q22 (s : State) : State :=
  ((q21 s).writeReg64 (.gpr 11) (cset (ConditionHolds .HI (q21 s).pstate))).advancePC

private def q23 (s : State) : State :=
  ((q22 s).writeReg64 (.gpr 11) (fits (resumeInput s).inFlight.toBitVec (resumeInput s).congestionWindow.toBitVec)).advancePC

private def q24 (s : State) : State :=
  ((q23 s).writeReg64 (.gpr 9) (bypass (resumeInput s) ||| reg (q23 s) 11)).advancePC

private def q25 (s : State) : State :=
  ((q24 s).writeReg64 (.gpr 9) (admission (resumeInput s))).advancePC

private theorem andEffect' (base : Word) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.logicalShift .W64 .AND (.gpr a) (.gpr a) (.gpr b) .LSL 0) s =
      (s.writeReg64 (.gpr a) (reg s a &&& reg s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, reg, evalLogical, shiftVal, shift64]

private theorem orEffect (base : Word) (s : State) (a b : BitVec 5) :
    (program base).evalInst (.logicalShift .W64 .ORR (.gpr a) (.gpr a) (.gpr b) .LSL 0) s =
      (s.writeReg64 (.gpr a) (reg s a ||| reg s b)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, reg, evalLogical, shiftVal, shift64]

private theorem cmpEffect (base : Word) (s : State) :
    (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 12) .LSL 0) s =
      (s.setPState (compareFlags (reg s 11) (reg s 12))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, State.writeReg64,
    reg, evalAddSub, shiftVal, shift64, compareFlags]

private theorem recorded {base : Word} {s : State} (e : Resume base s) :
    Logged base s
      [some (observeGate s middle[0]!),
       some (observeGate (q1 s) middle[1]!),
       some (observeGate (q2 s) middle[2]!),
       some (observeGate (q3 s) middle[3]!),
       some (observeGate (q4 s) middle[4]!),
       some (observeGate (q5 s) middle[5]!),
       some (observeGate (q6 s) middle[6]!),
       some (observeGate (q7 s) middle[7]!),
       some (observeGate (q8 s) middle[8]!),
       some (observeGate (q9 s) middle[9]!),
       some (observeGate (q10 s) middle[10]!),
       some (observeGate (q11 s) middle[11]!),
       some (observeGate (q12 s) middle[12]!),
       some (observeGate (q13 s) middle[13]!),
       some (observeGate (q14 s) middle[14]!),
       some (observeGate (q15 s) middle[15]!),
       some (observeGate (q16 s) middle[16]!),
       some (observeGate (q17 s) middle[17]!),
       some (observeGate (q18 s) middle[18]!),
       some (observeGate (q19 s) middle[19]!),
       some (observeGate (q20 s) middle[20]!),
       some (observeGate (q21 s) middle[21]!),
       some (observeGate (q22 s) middle[22]!),
       some (observeGate (q23 s) middle[23]!),
       some (observeGate (q24 s) middle[24]!)] (q25 s) ∧
      (q25 s).pc = base + 128 := by
  have step (i : Fin 25) (t u : State) (running : t.status = .Running) (mem : t.mem = s.mem)
      (pc : t.pc = s.pc + BitVec.ofNat 64 (4 * i.val))
      (effect : (program base).evalInst middle[i.val]! t = u) : Retired base middle[i.val]! t u := by
    apply retire e i running mem _ effect
    rw [pc, e.pc, BitVec.add_assoc, BitVec.ofNat_add]
    rfl
  have nextPC (t u : State) (off : Word) (before : t.pc = s.pc + off)
      (advance : u.pc = t.pc + 4) : u.pc = s.pc + (off + 4) := by
    rw [advance, before, BitVec.add_assoc]
  have pc0 : s.pc = s.pc + 0 := (BitVec.add_zero _).symm
  have h0 : Retired base middle[0]! s (q1 s) := by
    refine step ⟨0, by decide⟩ s (q1 s) e.running rfl pc0 ?_
    change (if !s.spAligned then _ else _) = _
    rw [e.aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canRead (s.sp + 16) 8 && s.mem.canRead (s.sp + 16 + 8) 8) then _ else _) = _
    have second : s.mem.canRead (s.sp + 16 + 8) 8 = true := by
      simpa [BitVec.add_assoc] using e.stack 24 (by decide)
    rw [e.stack 16 (by decide), second]
    change ((s.writeReg64 (.gpr 0) (saved s 16)).writeReg64 (.gpr 1)
      (s.mem.read64 (s.sp + 16 + 8))).advancePC = _
    simp [BitVec.add_assoc, q1, saved]
  have pc1 : (q1 s).pc = s.pc + 4 := nextPC s (q1 s) 0 pc0 rfl
  have h1 : Retired base middle[1]! (q1 s) (q2 s) := by
    refine step ⟨1, by decide⟩ (q1 s) (q2 s) e.running rfl pc1 ?_
    change (if !s.spAligned then _ else _) = _
    rw [e.aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canRead (s.sp + 32) 8 && s.mem.canRead (s.sp + 32 + 8) 8) then _ else _) = _
    have second : s.mem.canRead (s.sp + 32 + 8) 8 = true := by
      simpa [BitVec.add_assoc] using e.stack 40 (by decide)
    rw [e.stack 32 (by decide), second]
    change (((q1 s).writeReg64 (.gpr 2) (saved s 32)).writeReg64 (.gpr 3)
      (s.mem.read64 (s.sp + 32 + 8))).advancePC = _
    simp [BitVec.add_assoc, q2, saved]
  have pc2 : (q2 s).pc = s.pc + 8 := nextPC (q1 s) (q2 s) 4 pc1 rfl
  have h2 : Retired base middle[2]! (q2 s) (q3 s) := by
    refine step ⟨2, by decide⟩ (q2 s) (q3 s) e.running rfl pc2 ?_
    change (if !s.spAligned then _ else _) = _
    rw [e.aligned]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    change (if !(s.mem.canRead (s.sp + 48) 8) then _ else _) = _
    rw [e.stack 48 (by decide)]
    rfl
  have pc3 : (q3 s).pc = s.pc + 12 := nextPC (q2 s) (q3 s) 8 pc2 rfl
  have h3 : Retired base middle[3]! (q3 s) (q4 s) := by
    refine step ⟨3, by decide⟩ (q3 s) (q4 s) e.running rfl pc3 ?_
    change (if !(s.mem.canRead (saved s 24 + 0) 8 && s.mem.canRead (saved s 24 + 0 + 8) 8) then _ else _) = _
    rw [show saved s 24 + 0 = saved s 24 from BitVec.add_zero _, e.packet, e.refs]
    change (((q3 s).writeReg64 (.gpr 9) (s.mem.read64 (saved s 24 + 0))).writeReg64 (.gpr 10)
      (s.mem.read64 (saved s 24 + 0 + 8))).advancePC = _
    rw [show saved s 24 + 0 = saved s 24 from BitVec.add_zero _]
    rfl
  have pc4 : (q4 s).pc = s.pc + 16 := nextPC (q3 s) (q4 s) 12 pc3 rfl
  have h4 : Retired base middle[4]! (q4 s) (q5 s) := by
    refine step ⟨4, by decide⟩ (q4 s) (q5 s) e.running rfl pc4 ?_
    change (if !(s.mem.canRead (saved s 32 + 0) 8) then _ else _) = _
    have zero : saved s 32 + 0 = saved s 32 := BitVec.add_zero _
    rw [zero, e.space]
    change ((q4 s).writeReg64 (.gpr 11) (s.mem.read64 (saved s 32 + 0))).advancePC = _
    rw [zero]
    rfl
  have pc5 : (q5 s).pc = s.pc + 20 := nextPC (q4 s) (q5 s) 16 pc4 rfl
  have h5 : Retired base middle[5]! (q5 s) (q6 s) := by
    refine step ⟨5, by decide⟩ (q5 s) (q6 s) e.running rfl pc5 ?_
    change (if !(s.mem.canRead (saved s 40 + 0) 8) then _ else _) = _
    have zero : saved s 40 + 0 = saved s 40 := BitVec.add_zero _
    rw [zero, e.needs]
    change ((q5 s).writeReg64 (.gpr 12) (s.mem.read64 (saved s 40 + 0))).advancePC = _
    rw [zero]
    rfl
  have pc6 : (q6 s).pc = s.pc + 24 := nextPC (q5 s) (q6 s) 20 pc5 rfl
  have h6 : Retired base middle[6]! (q6 s) (q7 s) := by
    refine step ⟨6, by decide⟩ (q6 s) (q7 s) e.running rfl pc6 ?_
    rfl
  have pc7 : (q7 s).pc = s.pc + 28 := nextPC (q6 s) (q7 s) 24 pc6 rfl
  have h7 : Retired base middle[7]! (q7 s) (q8 s) := by
    refine step ⟨7, by decide⟩ (q7 s) (q8 s) e.running rfl pc7 ?_
    rfl
  have pc8 : (q8 s).pc = s.pc + 32 := nextPC (q7 s) (q8 s) 28 pc7 rfl
  have h8 : Retired base middle[8]! (q8 s) (q9 s) := by
    refine step ⟨8, by decide⟩ (q8 s) (q9 s) e.running rfl pc8 ?_
    rfl
  have pc9 : (q9 s).pc = s.pc + 36 := nextPC (q8 s) (q9 s) 32 pc8 rfl
  have h9 : Retired base middle[9]! (q9 s) (q10 s) := by
    refine step ⟨9, by decide⟩ (q9 s) (q10 s) e.running rfl pc9 ?_
    rfl
  have pc10 : (q10 s).pc = s.pc + 40 := nextPC (q9 s) (q10 s) 36 pc9 rfl
  have h10 : Retired base middle[10]! (q10 s) (q11 s) := by
    refine step ⟨10, by decide⟩ (q10 s) (q11 s) e.running rfl pc10 ?_
    exact orEffect base (q10 s) 10 12
  have pc11 : (q11 s).pc = s.pc + 44 := nextPC (q10 s) (q11 s) 40 pc10 rfl
  have h11 : Retired base middle[11]! (q11 s) (q12 s) := by
    refine step ⟨11, by decide⟩ (q11 s) (q12 s) e.running rfl pc11 ?_
    rfl
  have pc12 : (q12 s).pc = s.pc + 48 := nextPC (q11 s) (q12 s) 44 pc11 rfl
  have h12 : Retired base middle[12]! (q12 s) (q13 s) := by
    refine step ⟨12, by decide⟩ (q12 s) (q13 s) e.running rfl pc12 ?_
    rfl
  have pc13 : (q13 s).pc = s.pc + 52 := nextPC (q12 s) (q13 s) 48 pc12 rfl
  have h13 : Retired base middle[13]! (q13 s) (q14 s) := by
    refine step ⟨13, by decide⟩ (q13 s) (q14 s) e.running rfl pc13 ?_
    rfl
  have pc14 : (q14 s).pc = s.pc + 56 := nextPC (q13 s) (q14 s) 52 pc13 rfl
  have h14 : Retired base middle[14]! (q14 s) (q15 s) := by
    refine step ⟨14, by decide⟩ (q14 s) (q15 s) e.running rfl pc14 ?_
    rfl
  have pc15 : (q15 s).pc = s.pc + 60 := nextPC (q14 s) (q15 s) 56 pc14 rfl
  have h15 : Retired base middle[15]! (q15 s) (q16 s) := by
    refine step ⟨15, by decide⟩ (q15 s) (q16 s) e.running rfl pc15 ?_
    exact orEffect base (q15 s) 9 11
  have pc16 : (q16 s).pc = s.pc + 64 := nextPC (q15 s) (q16 s) 60 pc15 rfl
  have h16 : Retired base middle[16]! (q16 s) (q17 s) := by
    refine step ⟨16, by decide⟩ (q16 s) (q17 s) e.running rfl pc16 ?_
    change (if !(s.mem.canRead (saved s 16 + 0x8b0) 8) then _ else _) = _
    rw [e.flight]
    rfl
  have pc17 : (q17 s).pc = s.pc + 68 := nextPC (q16 s) (q17 s) 64 pc16 rfl
  have h17 : Retired base middle[17]! (q17 s) (q18 s) := by
    refine step ⟨17, by decide⟩ (q17 s) (q18 s) e.running rfl pc17 ?_
    change (if !(s.mem.canRead (saved s 16 + 0x8b8) 8) then _ else _) = _
    rw [e.window]
    rfl
  have pc18 : (q18 s).pc = s.pc + 72 := nextPC (q17 s) (q18 s) 68 pc17 rfl
  have h18 : Retired base middle[18]! (q18 s) (q19 s) := by
    refine step ⟨18, by decide⟩ (q18 s) (q19 s) e.running rfl pc18 ?_
    rfl
  have pc19 : (q19 s).pc = s.pc + 76 := nextPC (q18 s) (q19 s) 72 pc18 rfl
  have h19 : Retired base middle[19]! (q19 s) (q20 s) := by
    refine step ⟨19, by decide⟩ (q19 s) (q20 s) e.running rfl pc19 ?_
    rfl
  have pc20 : (q20 s).pc = s.pc + 80 := nextPC (q19 s) (q20 s) 76 pc19 rfl
  have h20 : Retired base middle[20]! (q20 s) (q21 s) := by
    refine step ⟨20, by decide⟩ (q20 s) (q21 s) e.running rfl pc20 ?_
    exact cmpEffect base (q20 s)
  have pc21 : (q21 s).pc = s.pc + 84 := nextPC (q20 s) (q21 s) 80 pc20 rfl
  have h21 : Retired base middle[21]! (q21 s) (q22 s) := by
    refine step ⟨21, by decide⟩ (q21 s) (q22 s) e.running rfl pc21 ?_
    rfl
  have pc22 : (q22 s).pc = s.pc + 88 := nextPC (q21 s) (q22 s) 84 pc21 rfl
  have h22 : Retired base middle[22]! (q22 s) (q23 s) := by
    refine step ⟨22, by decide⟩ (q22 s) (q23 s) e.running rfl pc22 ?_
    exact andEffect' base (q22 s) 11 13
  have pc23 : (q23 s).pc = s.pc + 92 := nextPC (q22 s) (q23 s) 88 pc22 rfl
  have h23 : Retired base middle[23]! (q23 s) (q24 s) := by
    refine step ⟨23, by decide⟩ (q23 s) (q24 s) e.running rfl pc23 ?_
    exact orEffect base (q23 s) 9 11
  have pc24 : (q24 s).pc = s.pc + 96 := nextPC (q23 s) (q24 s) 92 pc23 rfl
  have h24 : Retired base middle[24]! (q24 s) (q25 s) := by
    refine step ⟨24, by decide⟩ (q24 s) (q25 s) e.running rfl pc24 ?_
    exact andEffect' base (q24 s) 9 10
  have pc25 : (q25 s).pc = s.pc + 100 := nextPC (q24 s) (q25 s) 96 pc24 rfl
  constructor
  · exact Logged.next h0 <| Logged.next h1 <| Logged.next h2 <| Logged.next h3 <| Logged.next h4 <|
      Logged.next h5 <| Logged.next h6 <| Logged.next h7 <| Logged.next h8 <| Logged.next h9 <|
      Logged.next h10 <| Logged.next h11 <| Logged.next h12 <| Logged.next h13 <| Logged.next h14 <|
      Logged.next h15 <| Logged.next h16 <| Logged.next h17 <| Logged.next h18 <| Logged.next h19 <|
      Logged.next h20 <| Logged.next h21 <| Logged.next h22 <| Logged.next h23 <| Logged.next h24 <|
      Logged.done _
  · rw [pc25, e.pc, BitVec.add_assoc]
    rfl

theorem fetched_middle : MiddleExpected := by
  intro base s e
  obtain ⟨logged, pc⟩ := recorded e
  exact ⟨q25 s, logged.counted, e.running, pc, rfl, rfl, rfl, rfl,
    result (resumeInput s) (saved s 56)⟩

open Resources Contract

theorem middle_trace {base : Word} {s initial : State} (e : Resume base s)
    (ring : Word) (stack : s.sp = frameBase initial)
    (conn : saved s 16 = reg initial 0) (packet : saved s 24 = reg initial 1)
    (space : saved s 32 = reg initial 2) (needs : saved s 40 = reg initial 3) :
    Logged base s (expectedBlock (gateKey initial base ring) (armSuffix.take 25)) (q25 s) := by
  have log := (recorded e).1
  have pack : (q3 s).readReg64 .x1 = reg initial 1 := packet
  have spc : (q4 s).readReg64 (.gpr 2#5) = reg initial 2 := space
  have need : (q5 s).readReg64 (.gpr 3#5) = reg initial 3 := needs
  have flight : (q16 s).readReg64 .x0 = reg initial 0 := conn
  have window : (q17 s).readReg64 .x0 = reg initial 0 := conn
  have a : s.readReg64 .sp = frameBase initial := stack
  have b : (q1 s).readReg64 .sp = frameBase initial := stack
  have c : (q2 s).readReg64 .sp = frameBase initial := stack
  have advance (t u : State) (off : Word) (start : t.pc = base + off)
      (step : u.pc = t.pc + 4) : u.pc = base + (off + 4) := by
    rw [step, start, BitVec.add_assoc]
  have p1 : (q1 s).pc = base + 32 := advance s _ 28 e.pc rfl
  have p2 : (q2 s).pc = base + 36 := advance (q1 s) _ 32 p1 rfl
  have p3 : (q3 s).pc = base + 40 := advance (q2 s) _ 36 p2 rfl
  have p4 : (q4 s).pc = base + 44 := advance (q3 s) _ 40 p3 rfl
  have p5 : (q5 s).pc = base + 48 := advance (q4 s) _ 44 p4 rfl
  have p6 : (q6 s).pc = base + 52 := advance (q5 s) _ 48 p5 rfl
  have p7 : (q7 s).pc = base + 56 := advance (q6 s) _ 52 p6 rfl
  have p8 : (q8 s).pc = base + 60 := advance (q7 s) _ 56 p7 rfl
  have p9 : (q9 s).pc = base + 64 := advance (q8 s) _ 60 p8 rfl
  have p10 : (q10 s).pc = base + 68 := advance (q9 s) _ 64 p9 rfl
  have p11 : (q11 s).pc = base + 72 := advance (q10 s) _ 68 p10 rfl
  have p12 : (q12 s).pc = base + 76 := advance (q11 s) _ 72 p11 rfl
  have p13 : (q13 s).pc = base + 80 := advance (q12 s) _ 76 p12 rfl
  have p14 : (q14 s).pc = base + 84 := advance (q13 s) _ 80 p13 rfl
  have p15 : (q15 s).pc = base + 88 := advance (q14 s) _ 84 p14 rfl
  have p16 : (q16 s).pc = base + 92 := advance (q15 s) _ 88 p15 rfl
  have p17 : (q17 s).pc = base + 96 := advance (q16 s) _ 92 p16 rfl
  have p18 : (q18 s).pc = base + 100 := advance (q17 s) _ 96 p17 rfl
  have p19 : (q19 s).pc = base + 104 := advance (q18 s) _ 100 p18 rfl
  have p20 : (q20 s).pc = base + 108 := advance (q19 s) _ 104 p19 rfl
  have p21 : (q21 s).pc = base + 112 := advance (q20 s) _ 108 p20 rfl
  have p22 : (q22 s).pc = base + 116 := advance (q21 s) _ 112 p21 rfl
  have p23 : (q23 s).pc = base + 120 := advance (q22 s) _ 116 p22 rfl
  have p24 : (q24 s).pc = base + 124 := advance (q23 s) _ 120 p23 rfl
  simpa [middle, observeGate, e.pc, a, b, c, pack, spc, need, flight, window,
    p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24,
    expectedBlock, gateKey, armSuffix, Row.spans, Span.event, rd, BitVec.add_assoc] using log

private theorem appendSteps {p : Program} {s t u : State} {n m : Nat}
    (a : CountedSteps p n s t) (b : CountedSteps p m t u) : CountedSteps p (m + n) s u := by
  induction a with
  | zero => exact b
  | next head _ ih => exact .next head (ih b)

theorem fetched_suffix : SuffixExpected := by
  intro base s e ring
  obtain ⟨t, mid, live, pc, sp, mem, out, kept, value⟩ := fetched_middle base s e.toResume
  have exit : ExitEntry base t := by
    refine ⟨pc, live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [State.spAligned, sp] using e.aligned
    · rw [mem, sp]; exact e.ringReadable
    · rw [mem, sp]; exact e.frameReadable
    · rw [mem, sp]; exact e.returnReadable
    · rw [mem, out]; exact e.outputWritable
    · rw [out, sp]; exact e.frameSeparate
    · rw [out]; exact e.codeSeparate
    · rw [mem]; exact e.tailImage
  obtain ⟨u, tail, running, store, stack, fp, lr, status, ret, tailABI⟩ := fetched_exit base t exit
  refine ⟨u, appendSteps mid tail, running, ?_, ?_, ?_, ?_, status, ?_, tailABI.trans kept⟩
  · rw [store, exitMemory, value ring, mem, out]
  · rw [stack, sp]
  · rw [fp, mem, sp]
  · rw [lr, mem, sp]
  · rw [ret, mem, sp]

theorem counted_unique {p : Program} (internal : ∀ a, p.externAt? a = none)
    {n : Nat} {s a b : State} (x : CountedSteps p n s a) (y : CountedSteps p n s b) : a = b := by
  induction x generalizing b with
  | zero => cases y; rfl
  | next one _ ih =>
    cases y with
    | next other rest =>
      cases step_deterministic internal one other
      exact ih rest

theorem Logged.append {base : Word} {s t u : State} {xs ys : Observations}
    (first : Logged base s xs t) (second : Logged base t ys u) : Logged base s (xs ++ ys) u := by
  induction first with
  | done => exact second
  | next one _ ih => exact .next one (ih second)

theorem suffix_trace {base : Word} {s initial : State} (e : SuffixEntry base s)
    (ring : Word) (stack : s.sp = frameBase initial)
    (conn : saved s 16 = reg initial 0) (packet : saved s 24 = reg initial 1)
    (space : saved s 32 = reg initial 2) (needs : saved s 40 = reg initial 3)
    (output : saved s 48 = reg initial 4) :
    ∃ u, Logged base s (expectedBlock (gateKey initial base ring) armSuffix) u := by
  obtain ⟨t, mid, live, pc, sp, mem, out, _, _⟩ := fetched_middle base s e.toResume
  have exit : ExitEntry base t := by
    refine ⟨pc, live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [State.spAligned, sp] using e.aligned
    · rw [mem, sp]; exact e.ringReadable
    · rw [mem, sp]; exact e.frameReadable
    · rw [mem, sp]; exact e.returnReadable
    · rw [mem, out]; exact e.outputWritable
    · rw [out, sp]; exact e.frameSeparate
    · rw [out]; exact e.codeSeparate
    · rw [mem]; exact e.tailImage
  have logged := middle_trace e.toResume ring stack conn packet space needs
  have same := counted_unique (fun _ => rfl) mid logged.counted
  obtain ⟨u, epilogue⟩ := exit_trace exit ring (sp.trans stack) (out.trans output)
  rw [same] at epilogue
  have full := logged.append epilogue
  rw [expectedBlock, expectedBlock, ← List.map_append, List.take_append_drop] at full
  exact ⟨u, full⟩

end Quic.MayElicit.ARM64Frame
