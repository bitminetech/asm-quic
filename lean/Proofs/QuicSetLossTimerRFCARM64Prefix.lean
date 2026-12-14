import Proofs.QuicSetLossTimerRFCARM64Fetch
import Expected.QuicSetLossTimerRFCARM64
import Proofs.QuicCloseTimerARM64Prefix

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod (apart)
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.CloseTimer.ARM64 (frameImage statePerm subApart)

set_option maxRecDepth 4000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

private def instr : Nat → Instr
  | 0 => .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-80))
  | 1 => .addSubImm .W64 .ADD (.gpr 29) .sp 0 false
  | 2 => .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)
  | 3 => .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)
  | 4 => .logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0
  | 5 => .str .X64 .x1 (.Offset .sp 64)
  | 6 => .moveWide .W64 .MOVN (.gpr 21) 0 0
  | 7 => .moveWide .W64 .MOVZ (.gpr 20) 0 0
  | 8 => .logicalShift .W64 .ORR .x1 .xzr (.gpr 20) .LSL 0
  | 9 => .str .X64 .x1 (.Offset .sp 48)
  | 10 => .addSubImm .W64 .ADD .x0 .sp 48 false
  | 11 => .addSubImm .W64 .ADD .x1 .sp 56 false
  | _ => .bl (-0x1650)

private theorem instrDecode (i : Nat) (h : i < 13) :
    decode words[i]! = some (instr i) := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem imageDecodes :
    (words.map fun w => (decode w).isSome).all id = true := by decide +kernel

private def written : Nat → Nat
  | 0 => 0
  | 1 | 2 => 2
  | 3 => 4
  | 4 | 5 => 6
  | 6 | 7 | 8 | 9 => 7
  | _ => 8

private def storesAt (s : State) (n : Nat) : List (Word × Word) :=
  (prefixStores s).take (written n)

private def memoryAt (s : State) (n : Nat) : Memory :=
  (storesAt s n).foldl (fun m (a, v) => m.write64 a v) s.mem

private def atState (base : Word) (s : State) (n : Nat) : State :=
  if n = 0 then s
  else
    let f := frame s
    let t := (s.setMem (memoryAt s n)).writeReg64 .sp f
    let t := if n ≥ 2 then t.writeReg64 (.gpr 29) f else t
    let t := if n ≥ 5 then t.writeReg64 (.gpr 19) (ptr s 0) else t
    let t := if n ≥ 7 then t.writeReg64 (.gpr 21) unset else t
    let t := if n ≥ 8 then t.writeReg64 (.gpr 20) 0 else t
    let t := if n ≥ 9 then t.writeReg64 .x1 0 else t
    let t := if n ≥ 11 then t.writeReg64 .x0 (f + 48) else t
    let t := if n ≥ 12 then t.writeReg64 .x1 (f + 56) else t
    if n = 13 then (t.writeReg64 .lr (addr base 13)).setPC (spaceBase base)
    else t.setPC (addr base n)

private theorem alloc (base : Word) (s : State) (alignment : s.spAligned = true)
    (lo : s.mem.canWrite (frame s) 8 = true) (hi : s.mem.canWrite (frame s + 8) 8 = true) :
    (program base).evalInst (instr 0) s =
      (((s.setMem ((s.mem.write64 (frame s) (ptr s 29)).write64 (frame s + 8) (ptr s 30))).writeReg64 .sp
        (frame s)).advancePC) := by
  change (if !s.spAligned then _ else _) = _
  rw [alignment]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canWrite (s.sp + (-80#64)) 8 && s.mem.canWrite (s.sp + (-80#64) + 8) 8)
    then _ else _) = _
  simp only [← BitVec.sub_eq_add_neg]
  change (if !(s.mem.canWrite (frame s) 8 && s.mem.canWrite (frame s + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl

private theorem savePair (base : Word) (s : State) (a b : BitVec 5) (off : Word)
    (alignment : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp + off) 8 = true) (hi : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (ptr s a)).write64 (s.sp + off + 8) (ptr s b))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [alignment]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl

private theorem saveWord (base : Word) (s : State) (off : Word) (r : Reg)
    (alignment : s.spAligned = true) (permission : s.mem.canWrite (s.sp + off) 8 = true) :
    (program base).evalInst (.str .X64 r (.Offset .sp off)) s =
      (s.setMem (s.mem.write64 (s.sp + off) (s.readReg64 r))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [alignment]
  change (if !(s.mem.canWrite (s.sp + off) 8) then _ else _) = _
  rw [permission]
  rfl

private theorem addClear (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  bv_omega

private theorem addStack (base : Word) (s : State) (dst : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD dst .sp imm false) s =
      (s.writeReg64 dst (s.sp + imm.zeroExtend 64)).advancePC := by
  change (s.writeReg64 dst (AddWithCarry64 s.sp (imm.zeroExtend 64) false).1).advancePC = _
  rw [addClear]


private theorem frameAlign (s : State) (alignment : s.sp.toNat % 16 = 0) :
    (frame s).toNat % 16 = 0 := by
  unfold frame
  rw [BitVec.toNat_sub]
  have bound := s.sp.isLt
  change (2 ^ 64 - 80 + s.sp.toNat) % 2 ^ 64 % 16 = 0
  omega

private theorem writeAllowed (base : Word) (s : State) (entry : PrefixEntry base s)
    (atStep : Nat) (slot : Fin 9) :
    (memoryAt s atStep).canWrite (frame s + BitVec.ofNat 64 (8 * slot)) 8 = true := by
  unfold memoryAt
  rw [statePerm]
  exact entry.frameWritable slot

private theorem atSP (base : Word) (s : State) (i : Nat) (hi : i ≠ 0) :
    (atState base s i).sp = frame s := by
  simp only [atState, hi, if_false, apply_ite State.sp, State.setPC, State.setMem,
    State.writeReg64, State.writeReg, ite_self]

private theorem atMem (base : Word) (s : State) (i : Nat) :
    (atState base s i).mem = memoryAt s i := by
  by_cases zero : i = 0
  · subst i; rfl
  · simp only [atState, zero, if_false, apply_ite State.mem, State.setPC, State.setMem,
      State.writeReg64, State.writeReg, ite_self]

private theorem alignedAt (base : Word) (s : State) (e : PrefixEntry base s) (i : Nat) :
    (atState base s i).spAligned = true := by
  have alignedWord (w : Word) (h : w.toNat % 16 = 0) : w &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change w.toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  by_cases zero : i = 0
  · subst i
    change s.spAligned = true
    simp [State.spAligned, alignedWord _ e.stackAlignment]
  · simp [State.spAligned, atSP _ _ _ zero, alignedWord _ (frameAlign s e.stackAlignment)]

private theorem stepPair (base : Word) (s : State) (e : PrefixEntry base s) (i : Nat)
    (iPositive : i ≠ 0) (a b : BitVec 5) (slot : Fin 8) :
    let t := atState base s i
    let o := BitVec.ofNat 64 (8 * slot.val)
    (program base).evalInst (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp o)) t =
      (t.setMem ((t.mem.write64 (frame s + o) (ptr t a)).write64 (frame s + o + 8) (ptr t b))).advancePC := by
  dsimp only
  have stack := atSP base s i iPositive
  have first := writeAllowed base s e i ⟨slot.val, by omega⟩
  have second := writeAllowed base s e i ⟨slot.val + 1, by omega⟩
  apply (savePair base (atState base s i) a b _ (alignedAt base s e i) ?_ ?_).trans
  · rw [stack]
  · simpa only [stack, atMem] using first
  · rw [stack, atMem, BitVec.add_assoc]
    change (memoryAt s i).canWrite (frame s + (BitVec.ofNat 64 (8 * slot.val) + BitVec.ofNat 64 8)) 8 = true
    rw [← BitVec.ofNat_add]
    simpa only [Fin.val_mk, Nat.mul_succ] using second

private theorem stepWord (base : Word) (s : State) (e : PrefixEntry base s) (i : Nat)
    (iPositive : i ≠ 0) (r : Reg) (slot : Fin 9) :
    let t := atState base s i
    let o := BitVec.ofNat 64 (8 * slot.val)
    (program base).evalInst (.str .X64 r (.Offset .sp o)) t =
      (t.setMem (t.mem.write64 (frame s + o) (t.readReg64 r))).advancePC := by
  dsimp only
  have stack := atSP base s i iPositive
  apply (saveWord base (atState base s i) _ r (alignedAt base s e i) ?_).trans
  · rw [stack]
  · simpa only [stack, atMem] using writeAllowed base s e i slot

private theorem evalAt (base : Word) (s : State) (e : PrefixEntry base s) (i : Nat) (hi : i < 13) :
    (program base).evalInst (instr i) (atState base s i) = atState base s (i + 1) := by
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (program base).evalInst (instr 0) s = _
    rw [alloc base s (alignedAt base s e 0) (by simpa using e.frameWritable 0) (e.frameWritable 1)]
    simp [atState, memoryAt, storesAt, written, prefixStores, State.setMem, State.writeReg64,
      State.writeReg, State.advancePC, State.setPC, e.pc, addr]
  · change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) _ = _
    rw [addStack]
    simp [atState, addr, State.writeReg64, State.writeReg, State.advancePC, State.setPC,
      State.setMem, memoryAt, storesAt, written, BitVec.add_assoc]
  · rw [show instr 2 = .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16) from rfl]
    have step := stepPair base s e 2 (by decide) 19 20 2
    rw [show BitVec.ofNat 64 (8 * (2 : Fin 8).val) = 16 by decide] at step
    rw [step]
    simp [atState, memoryAt, storesAt, written, prefixStores, State.setMem, State.writeReg64,
      State.writeReg, State.advancePC, State.setPC, State.readReg64, ptr, RegFile.read,
      RegFile.write, addr, BitVec.add_assoc]
  · rw [show instr 3 = .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32) from rfl]
    have step := stepPair base s e 3 (by decide) 21 22 4
    rw [show BitVec.ofNat 64 (8 * (4 : Fin 8).val) = 32 by decide] at step
    rw [step]
    simp [atState, memoryAt, storesAt, written, prefixStores, State.setMem, State.writeReg64,
      State.writeReg, State.advancePC, State.setPC, State.readReg64, ptr, RegFile.read,
      RegFile.write, addr, BitVec.add_assoc]
  · simp [instr, program, Program.evalInst, execInstWithSvc, atState, State.advancePC,
      State.setPC, State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.setMem, evalLogical, shiftVal, shift64, ptr,
      RegFile.read, RegFile.write, addr, BitVec.add_assoc, memoryAt, storesAt, written]
  · rw [show instr 5 = .str .X64 .x1 (.Offset .sp 64) from rfl]
    have step := stepWord base s e 5 (by decide) .x1 8
    rw [show BitVec.ofNat 64 (8 * (8 : Fin 9).val) = 64 by decide] at step
    rw [step]
    simp [atState, memoryAt, storesAt, written, prefixStores, State.setMem, State.writeReg64,
      State.writeReg, State.advancePC, State.setPC, State.readReg64, ptr, RegFile.read,
      RegFile.write, addr, BitVec.add_assoc]
  · simp [instr, program, Program.evalInst, execInstWithSvc, atState, State.advancePC,
      State.setPC, State.writeReg64, State.writeReg, State.readReg64, ptr, unset,
      RegFile.read, RegFile.write, addr, BitVec.add_assoc, memoryAt, storesAt, written]
  · simp [instr, program, Program.evalInst, execInstWithSvc, atState, State.advancePC,
      State.setPC, State.writeReg64, State.writeReg, State.readReg64, ptr,
      RegFile.read, RegFile.write, addr, BitVec.add_assoc, memoryAt, storesAt, written]
  · simp [instr, program, Program.evalInst, execInstWithSvc, atState, State.advancePC,
      State.setPC, State.writeReg64, State.writeReg, State.readReg64, State.readReg, State.setMem, evalLogical, shiftVal, shift64, ptr,
      RegFile.read, RegFile.write, addr, BitVec.add_assoc, memoryAt, storesAt, written]
  · rw [show instr 9 = .str .X64 .x1 (.Offset .sp 48) from rfl]
    have step := stepWord base s e 9 (by decide) .x1 6
    rw [show BitVec.ofNat 64 (8 * (6 : Fin 9).val) = 48 by decide] at step
    rw [step]
    simp [atState, memoryAt, storesAt, written, prefixStores, State.setMem, State.writeReg64,
      State.writeReg, State.advancePC, State.setPC, State.readReg64, ptr, RegFile.read,
      RegFile.write, addr, BitVec.add_assoc]
  · change (program base).evalInst (.addSubImm .W64 .ADD .x0 .sp 48 false) _ = _
    rw [addStack]
    simp [atState, addr, State.writeReg64, State.writeReg, State.advancePC, State.setPC,
      State.setMem, memoryAt, storesAt, written, BitVec.add_assoc]
  · change (program base).evalInst (.addSubImm .W64 .ADD .x1 .sp 56 false) _ = _
    rw [addStack]
    simp [atState, addr, State.writeReg64, State.writeReg, State.advancePC, State.setPC,
      State.setMem, memoryAt, storesAt, written, BitVec.add_assoc]
  · change (((atState base s 12).writeReg64 .lr ((atState base s 12).pc + 4)).setPC
      ((atState base s 12).pc + (-0x1650))) = _
    simp [atState, addr, spaceBase, Artifact.calleeOffset, memoryAt, storesAt, written,
      State.writeReg64, State.writeReg, State.setPC, RegFile.write, BitVec.add_assoc]


private theorem storesSeparate (base : Word) (s : State) (e : PrefixEntry base s) (i : Nat) :
    ∀ a ∈ storesAt s i, apart base (4 * words.length) a.1 8 := by
  have subregion (j : Nat) (hj : j + 8 ≤ 80) :
      apart base (4 * words.length) (frame s + BitVec.ofNat 64 j) 8 := by
    simpa only [BitVec.add_zero] using subApart e.codeSeparation (i := 0) (j := j)
      (m := 4 * words.length) (n := 8) (by omega) hj
  intro a ha
  have member := List.mem_of_mem_take ha
  simp only [prefixStores, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using subregion 0 (by decide)
  · exact subregion 8 (by decide)
  · exact subregion 16 (by decide)
  · exact subregion 24 (by decide)
  · exact subregion 32 (by decide)
  · exact subregion 40 (by decide)
  · exact subregion 64 (by decide)
  · exact subregion 48 (by decide)

private theorem runningAt (base : Word) (s : State) (e : PrefixEntry base s) (i : Nat) :
    (atState base s i).status = .Running := by
  simp only [atState, apply_ite State.status, State.setPC, State.setMem,
    State.writeReg64, State.writeReg, ite_self, e.running]

private theorem alias0 (s : State) (v : Word) :
    passive (s.writeReg64 .x0 v) = passive s := passiveR0 _ _
private theorem alias1 (s : State) (v : Word) :
    passive (s.writeReg64 .x1 v) = passive s := passiveR1 _ _
private theorem alias30 (s : State) (v : Word) :
    passive (s.writeReg64 .lr v) = passive s := passiveR30 _ _

private theorem fetchStep (base : Word) (s : State) (e : PrefixEntry base s) (i : Nat) (hi : i < 13)
    {trace : List Event} (tail : Retired (program base) (atState base s (i + 1)) trace (atState base s 13)) :
    Retired (program base) (atState base s i)
      (observe (atState base s i) (instr i) :: trace) (atState base s 13) := by
  have pc : (atState base s i).pc = addr base i := by
    by_cases zero : i = 0
    · subst i; simpa [atState, addr] using e.pc
    · simp [atState, zero, Nat.ne_of_lt hi, State.setPC]
  have hload : HasImage base (memoryAt s i) :=
    frameImage s.mem (storesAt s i) e.image (storesSeparate base s e i)
  let index : Fin words.length := ⟨i, by change i < 113; omega⟩
  obtain ⟨aligned, executable, word⟩ := hload index
  change (addr base i).toNat % 4 = 0 at aligned
  change (memoryAt s i).canExec (addr base i) 4 = true at executable
  change (memoryAt s i).read32 (addr base i) = words[index.val] at word
  have fetch : (program base).fetchMem (atState base s i).mem (atState base s i).pc = some (instr i) := by
    rw [atMem, pc]
    simp only [Program.fetchMem, aligned, executable, word, Bool.not_true, if_false, ne_eq, not_true_eq_false]
    change decode words[index.val] = some (instr i)
    rw [← getElem!_pos words index.val index.isLt]
    exact instrDecode i hi
  rw [← evalAt base s e i hi] at tail
  refine .next (runningAt base s e i) fetch ?_ tail
  rw [evalAt base s e i hi]
  have keep (n : Nat) : passive (atState base s n) = passive s := by
    have iteRule (p : Prop) [Decidable p] (t u : State) :
        passive (if p then t else u) = if p then passive t else passive u := by split <;> rfl
    simp only [atState,iteRule,alias0,alias1,alias30,passivePC,passiveMem,passiveSP,passiveR0,
      passiveR1,passiveR19,passiveR20,passiveR21,passiveR29,passiveR30,ite_self]
  rw [keep,keep]

theorem prefix_equal : PrefixExpected := by
  intro base s e
  let t := atState base s 13
  have final := Retired.done (p := program base) t
  have h12 := fetchStep base s e 12 (by decide) final
  have h11 := fetchStep base s e 11 (by decide) h12
  have h10 := fetchStep base s e 10 (by decide) h11
  have h9 := fetchStep base s e 9 (by decide) h10
  have h8 := fetchStep base s e 8 (by decide) h9
  have h7 := fetchStep base s e 7 (by decide) h8
  have h6 := fetchStep base s e 6 (by decide) h7
  have h5 := fetchStep base s e 5 (by decide) h6
  have h4 := fetchStep base s e 4 (by decide) h5
  have h3 := fetchStep base s e 3 (by decide) h4
  have h2 := fetchStep base s e 2 (by decide) h3
  have h1 := fetchStep base s e 1 (by decide) h2
  have h0 := fetchStep base s e 0 (by decide) h1
  refine ⟨t, ?_, rfl, runningAt base s e 13, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have traces : (List.range 13).map (fun i => observe (atState base s i) (instr i)) =
      prefixTrace base s := by
    have span : List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] := by decide
    rw [span]
    simp only [List.map_cons, List.map_nil]
    simp [prefixTrace, observe, Quic.PTOPeriod.ARM64.observe, instr, atState, addr, e.pc,
      State.setPC, State.setMem, State.writeReg64, State.writeReg, frame, BitVec.sub_eq_add_neg]
  rw [← traces]
  exact h0

end Quic.SetLossTimer.RFC9002.ARM64
