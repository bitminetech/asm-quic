import Expected.QuicTPIntARM64Prefix
import Proofs.QuicTPIntARM64
import Proofs.QuicVlenARM64
import Proofs.QuicCloseTimerARM64Prefix

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)
open Quic.CloseTimer.ARM64 (frameImage statePerm subApart apartSymm write64_canRead write64_readOutside)

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private def inst : Nat → Instr
  | 0 => .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))
  | 1 => .addSubImm .W64 .ADD (.gpr 29) .sp 0 false
  | 2 => .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)
  | 3 => .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)
  | 4 => .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)
  | 5 => .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)
  | 6 => .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)
  | 7 => .addSubImm .W64 .SUB .sp .sp 80 false
  | 8 => .ldr .W64 .X64 false (.gpr 20) (.Offset .x0 0)
  | 9 => .ldr .W64 .X64 false (.gpr 19) (.Offset .x1 0)
  | 10 => .ldr .W64 .X64 false (.gpr 21) (.Offset .x2 0)
  | 11 => .logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 3) .LSL 0
  | 12 => .logicalShift .W64 .ORR .x0 .xzr .x1 .LSL 0
  | 13 => .addSubImm .W64 .ADD .x1 .sp 24 false
  | _ => .bl (-0x53a8)

private theorem instDecodes (i : Nat) (bound : i < 15) :
    Arm64.decode words[i]! = some (inst i) := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def stores (s : State) (n : Nat) : List (Word × Word) :=
  (saveWords s).take (if n = 0 then 0 else if n ≤ 2 then 2 else 2 * (n - 1))

private def stateAt (base : Word) (s : State) (n : Nat) : State :=
  if n = 0 then s else
  let t := (s.setMem (writeWords s.mem (stores s n))).writeReg64 .sp
    (if n < 8 then saveBase s else stackBase s)
  let t := if n ≥ 2 then t.writeReg64 (.gpr 29) (saveBase s) else t
  let t := if n ≥ 9 then t.writeReg64 (.gpr 20) (s.mem.read64 (ptr s 0)) else t
  let t := if n ≥ 10 then t.writeReg64 (.gpr 19) (s.mem.read64 (ptr s 1)) else t
  let t := if n ≥ 11 then t.writeReg64 (.gpr 21) (s.mem.read64 (ptr s 2)) else t
  let t := if n ≥ 12 then t.writeReg64 (.gpr 22) (ptr s 3) else t
  let t := if n ≥ 13 then t.writeReg64 .x0 (ptr s 1) else t
  let t := if n ≥ 14 then t.writeReg64 .x1 (stackBase s + 24) else t
  if n = 15 then (t.writeReg64 .lr (addr base 15)).setPC (widthBase base)
  else t.setPC (addr base n)

private theorem save (p : Program) (s : State) (r r' : Reg) (off : Word)
    (align : s.spAligned = true) (lo : s.mem.canWrite (s.sp + off) 8 = true)
    (hi : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    p.evalInst (.stp .W64 r r' (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 r)).write64
        (s.sp + off + 8) (s.readReg64 r'))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [align]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl

private theorem savePre (p : Program) (s : State) (r r' : Reg) (off : Word)
    (align : s.spAligned = true) (lo : s.mem.canWrite (s.sp + off) 8 = true)
    (hi : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    p.evalInst (.stp .W64 r r' (.PreIndex .sp off)) s =
      ((s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 r)).write64
        (s.sp + off + 8) (s.readReg64 r'))).writeReg64 .sp (s.sp + off)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [align]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl

private theorem loadArg (p : Program) (s : State) (dst src : BitVec 5)
    (readable : s.mem.canRead (ptr s src) 8 = true) :
    p.evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) 0)) s =
      (s.writeReg64 (.gpr dst) (s.mem.read64 (ptr s src))).advancePC := by
  change (if !(s.mem.canRead (ptr s src + 0) 8) then _ else _) = _
  have permit : s.mem.canRead (s.readReg64 (.gpr src)) 8 = true := readable
  simp [ptr, permit, State.writeReg, Memory.readSized]

private theorem setRegAdd (p : Program) (s : State) (dst : Reg) (imm : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADD dst .sp imm false) s =
      (s.writeReg64 dst (s.sp + imm.zeroExtend 64)).advancePC := by
  change (s.writeReg64 dst (AddWithCarry64 s.sp (imm.zeroExtend 64) false).1).advancePC = _
  have addition : (AddWithCarry64 s.sp (imm.zeroExtend 64) false).1 =
      s.sp + imm.zeroExtend 64 := by
    change (0#65 + ((imm.zeroExtend 64).setWidth 65 + s.sp.setWidth 65)).setWidth 64 = _
    all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)
  rw [addition]

private theorem setRegSub (p : Program) (s : State) (imm : BitVec 12) :
    p.evalInst (.addSubImm .W64 .SUB .sp .sp imm false) s =
      (s.writeReg64 .sp (s.sp - imm.zeroExtend 64)).advancePC := by
  change (s.writeReg64 .sp (AddWithCarry64 s.sp (~~~(imm.zeroExtend 64)) true).1).advancePC = _
  have subtraction : (AddWithCarry64 s.sp (~~~(imm.zeroExtend 64)) true).1 =
      s.sp - imm.zeroExtend 64 := by
    change (1#65 + ((~~~(imm.zeroExtend 64)).setWidth 65 + s.sp.setWidth 65)).setWidth 64 = _
    all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)
  rw [subtraction]

private theorem copyReg (p : Program) (s : State) (dst src : BitVec 5) :
    p.evalInst (.logicalShift .W64 .ORR (.gpr dst) .xzr (.gpr src) .LSL 0) s =
      (s.writeReg64 (.gpr dst) (ptr s src)).advancePC := by
  change (s.writeReg64 (.gpr dst) (0 ||| (ptr s src <<< 0))).advancePC = _
  simp

private theorem alignedMask (w : Word) (h : w.toNat % 16 = 0) : w &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change w.toNat &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

private theorem saveAligned (s : State) (h : s.sp.toNat % 16 = 0) :
    (saveBase s).toNat % 16 = 0 := by
  unfold saveBase
  rw [BitVec.toNat_sub]
  have bounded := s.sp.isLt
  change (2^64 - 96 + s.sp.toNat) % 2^64 % 16 = 0
  omega

private theorem framePermitted (base : Word) (s : State) (e : PrefixEntry base s)
    (i : Nat) (hi : i < 12) :
    s.mem.canWrite (saveBase s + BitVec.ofNat 64 (8 * i)) 8 = true := by
  have writable := e.stackWritable ⟨i + 10, by omega⟩
  dsimp only at writable
  have addressEq : stackBase s + BitVec.ofNat 64 (8 * (i + 10)) =
      saveBase s + BitVec.ofNat 64 (8 * i) := by
    rw [Nat.mul_add, BitVec.ofNat_add]
    unfold stackBase saveBase
    all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)
  rw [addressEq] at writable
  exact writable


private theorem frameSeparated {s : State} {a : Word} {n j : Nat}
    (disjoint : apart a n (stackBase s) 176) (w : Word × Word) (member : w ∈ stores s j) :
    apart a n w.1 8 := by
  have member' : w ∈ saveWords s := List.mem_of_mem_take member
  have eight (i : Nat) (hi : i ≤ 88) :
      apart a n (saveBase s + BitVec.ofNat 64 i) 8 := by
    have address : saveBase s + BitVec.ofNat 64 i = stackBase s + BitVec.ofNat 64 (i + 80) := by
      rw [BitVec.ofNat_add]
      unfold saveBase stackBase
      all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)
    rw [address]
    simpa only [BitVec.add_zero] using
      subApart disjoint (i := 0) (j := i + 80) (m := n) (n := 8) (by omega) (by omega)
  simp only [saveWords, List.mem_cons, List.not_mem_nil, or_false] at member'
  rcases member' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact eight _ (by decide) | simpa only [BitVec.add_zero] using eight 0 (by decide)

private theorem readWords (m : Memory) (xs : List (Word × Word)) (a : Word)
    (ok : m.canRead a 8 = true) : (writeWords m xs).canRead a 8 = true := by
  induction xs generalizing m with
  | nil => exact ok
  | cons head tail ih =>
    exact ih _ (write64_canRead m head.1 a head.2 8 ok)

private theorem readOutside (m : Memory) (xs : List (Word × Word)) (a : Word)
    (sep : ∀ w ∈ xs, apart a 8 w.1 8) : (writeWords m xs).read64 a = m.read64 a := by
  induction xs generalizing m with
  | nil => rfl
  | cons head tail ih =>
    change (writeWords (m.write64 head.1 head.2) tail).read64 a = _
    rw [ih _ (fun x hx => sep x (List.mem_cons_of_mem _ hx))]
    exact write64_readOutside _ _ _ _ (sep head (by simp))

private theorem evalPrefix0 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 0) (stateAt base s 0) = stateAt base s 1 := by
  have sameFrame : s.sp + (-96 : Word) = saveBase s := by
    unfold saveBase
    rw [BitVec.sub_eq_add_neg]
  have firstAlign : s.spAligned = true := by
    simp [State.spAligned, alignedMask _ e.stackAligned]
  have low : s.mem.canWrite (s.sp + (-96 : Word)) 8 = true := by
    rw [sameFrame]
    simpa using framePermitted base s e 0 (by decide)
  have high : s.mem.canWrite (s.sp + (-96 : Word) + 8) 8 = true := by
    rw [sameFrame]
    exact framePermitted base s e 1 (by decide)
  change (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s = _
  rw [savePre _ _ _ _ _ firstAlign low high, sameFrame]
  change ((s.setMem (writeWords s.mem (stores s 1))).writeReg64 .sp (saveBase s)).advancePC = _
  have pc : s.pc + 4#64 = addr base 1 := by rw [e.pc]; rfl
  conv => lhs; unfold State.advancePC
  rw [show ((s.setMem (writeWords s.mem (stores s 1))).writeReg64 .sp (saveBase s)).pc = s.pc from rfl, pc]
  rfl

private theorem evalPrefix1 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 1) (stateAt base s 1) = stateAt base s 2 := by
  have hwrite (j : Nat) (hj : j < 12) :=
    framePermitted base s e j hj
  have firstAlign : s.spAligned = true := by
    simp [State.spAligned, alignedMask _ e.stackAligned]
  have nextAlign : saveBase s &&& 15#64 = 0#64 :=
    alignedMask _ (saveAligned s e.stackAligned)
  simp only [inst]
  rw [setRegAdd]
  simp [stateAt, State.writeReg64, State.advancePC, State.setPC, State.readReg64, RegFile.write, addr]
  all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)

private theorem evalPrefix2 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 2) (stateAt base s 2) = stateAt base s 3 := by
  have hwrite (j : Nat) (hj : j < 12) :=
    framePermitted base s e j hj
  have firstAlign : s.spAligned = true := by
    simp [State.spAligned, alignedMask _ e.stackAligned]
  have nextAlign : saveBase s &&& 15#64 = 0#64 :=
    alignedMask _ (saveAligned s e.stackAligned)
  simp only [inst]
  rw [save]
  · simp [stateAt, stores, saveWords, writeWords, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, State.readReg64, RegFile.write, RegFile.read, ptr, addr, BitVec.add_assoc]
    all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)
  · simp [stateAt, State.spAligned, State.writeReg64, State.setPC, nextAlign]
  · change (writeWords s.mem (stores s 2)).canWrite (saveBase s + 16) 8 = true
    rw [writeWords, statePerm]
    exact hwrite 2 (by decide)
  · change (writeWords s.mem (stores s 2)).canWrite (saveBase s + 16 + 8) 8 = true
    rw [writeWords, statePerm, BitVec.add_assoc]
    exact hwrite 3 (by decide)

private theorem evalPrefix3 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 3) (stateAt base s 3) = stateAt base s 4 := by
  have hwrite (j : Nat) (hj : j < 12) :=
    framePermitted base s e j hj
  have firstAlign : s.spAligned = true := by
    simp [State.spAligned, alignedMask _ e.stackAligned]
  have nextAlign : saveBase s &&& 15#64 = 0#64 :=
    alignedMask _ (saveAligned s e.stackAligned)
  simp only [inst]
  rw [save]
  · simp [stateAt, stores, saveWords, writeWords, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, State.readReg64, RegFile.write, RegFile.read, ptr, addr, BitVec.add_assoc]
    all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)
  · simp [stateAt, State.spAligned, State.writeReg64, State.setPC, nextAlign]
  · change (writeWords s.mem (stores s 3)).canWrite (saveBase s + 32) 8 = true
    rw [writeWords, statePerm]
    exact hwrite 4 (by decide)
  · change (writeWords s.mem (stores s 3)).canWrite (saveBase s + 32 + 8) 8 = true
    rw [writeWords, statePerm, BitVec.add_assoc]
    exact hwrite 5 (by decide)

private theorem evalPrefix4 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 4) (stateAt base s 4) = stateAt base s 5 := by
  have hwrite (j : Nat) (hj : j < 12) :=
    framePermitted base s e j hj
  have firstAlign : s.spAligned = true := by
    simp [State.spAligned, alignedMask _ e.stackAligned]
  have nextAlign : saveBase s &&& 15#64 = 0#64 :=
    alignedMask _ (saveAligned s e.stackAligned)
  simp only [inst]
  rw [save]
  · simp [stateAt, stores, saveWords, writeWords, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, State.readReg64, RegFile.write, RegFile.read, ptr, addr, BitVec.add_assoc]
    all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)
  · simp [stateAt, State.spAligned, State.writeReg64, State.setPC, nextAlign]
  · change (writeWords s.mem (stores s 4)).canWrite (saveBase s + 48) 8 = true
    rw [writeWords, statePerm]
    exact hwrite 6 (by decide)
  · change (writeWords s.mem (stores s 4)).canWrite (saveBase s + 48 + 8) 8 = true
    rw [writeWords, statePerm, BitVec.add_assoc]
    exact hwrite 7 (by decide)

private theorem evalPrefix5 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 5) (stateAt base s 5) = stateAt base s 6 := by
  have hwrite (j : Nat) (hj : j < 12) :=
    framePermitted base s e j hj
  have firstAlign : s.spAligned = true := by
    simp [State.spAligned, alignedMask _ e.stackAligned]
  have nextAlign : saveBase s &&& 15#64 = 0#64 :=
    alignedMask _ (saveAligned s e.stackAligned)
  simp only [inst]
  rw [save]
  · simp [stateAt, stores, saveWords, writeWords, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, State.readReg64, RegFile.write, RegFile.read, ptr, addr, BitVec.add_assoc]
    all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)
  · simp [stateAt, State.spAligned, State.writeReg64, State.setPC, nextAlign]
  · change (writeWords s.mem (stores s 5)).canWrite (saveBase s + 64) 8 = true
    rw [writeWords, statePerm]
    exact hwrite 8 (by decide)
  · change (writeWords s.mem (stores s 5)).canWrite (saveBase s + 64 + 8) 8 = true
    rw [writeWords, statePerm, BitVec.add_assoc]
    exact hwrite 9 (by decide)

private theorem evalPrefix6 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 6) (stateAt base s 6) = stateAt base s 7 := by
  have hwrite (j : Nat) (hj : j < 12) :=
    framePermitted base s e j hj
  have firstAlign : s.spAligned = true := by
    simp [State.spAligned, alignedMask _ e.stackAligned]
  have nextAlign : saveBase s &&& 15#64 = 0#64 :=
    alignedMask _ (saveAligned s e.stackAligned)
  simp only [inst]
  rw [save]
  · simp [stateAt, stores, saveWords, writeWords, State.writeReg64, State.setMem, State.setPC,
      State.advancePC, State.readReg64, RegFile.write, RegFile.read, ptr, addr, BitVec.add_assoc]
    all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)
  · simp [stateAt, State.spAligned, State.writeReg64, State.setPC, nextAlign]
  · change (writeWords s.mem (stores s 6)).canWrite (saveBase s + 80) 8 = true
    rw [writeWords, statePerm]
    exact hwrite 10 (by decide)
  · change (writeWords s.mem (stores s 6)).canWrite (saveBase s + 80 + 8) 8 = true
    rw [writeWords, statePerm, BitVec.add_assoc]
    exact hwrite 11 (by decide)

private theorem evalPrefix7 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 7) (stateAt base s 7) = stateAt base s 8 := by
  simp only [inst]
  rw [setRegSub]
  simp [stateAt, stores, saveWords, writeWords, State.writeReg64, State.advancePC, State.setPC,
    State.readReg64, RegFile.write, saveBase, stackBase, addr]
  all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)

private theorem evalPrefix8 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 8) (stateAt base s 8) = stateAt base s 9 := by
  simp only [inst]
  rw [loadArg]
  · have sep : ∀ w ∈ stores s 8, apart (ptr s 0) 8 w.1 8 :=
      frameSeparated (e.inputStack ⟨0, by decide⟩)
    have same := readOutside s.mem (stores s 8) (ptr s 0) sep
    simp [stateAt, State.writeReg64, State.advancePC, State.setPC, State.setMem,
      State.readReg64, RegFile.read, RegFile.write, ptr, addr, stores, saveWords, writeWords] at same ⊢
    rw [same]
    all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)
  · have access := readWords s.mem (stores s 8) (ptr s 0) e.idReadable
    simpa [stateAt, State.writeReg64, State.setPC, State.setMem, State.readReg64,
      RegFile.read, RegFile.write, ptr] using access

private theorem evalPrefix9 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 9) (stateAt base s 9) = stateAt base s 10 := by
  simp only [inst]
  rw [loadArg]
  · have sep : ∀ w ∈ stores s 9, apart (ptr s 1) 8 w.1 8 :=
      frameSeparated (e.inputStack ⟨1, by decide⟩)
    have same := readOutside s.mem (stores s 9) (ptr s 1) sep
    simp [stateAt, State.writeReg64, State.advancePC, State.setPC, State.setMem,
      State.readReg64, RegFile.read, RegFile.write, ptr, addr, stores, saveWords, writeWords] at same ⊢
    rw [same]
    all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)
  · have access := readWords s.mem (stores s 9) (ptr s 1) e.valueReadable
    simpa [stateAt, State.writeReg64, State.setPC, State.setMem, State.readReg64,
      RegFile.read, RegFile.write, ptr] using access

private theorem evalPrefix10 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 10) (stateAt base s 10) = stateAt base s 11 := by
  simp only [inst]
  rw [loadArg]
  · have sep : ∀ w ∈ stores s 10, apart (ptr s 2) 8 w.1 8 :=
      frameSeparated (e.inputStack ⟨2, by decide⟩)
    have same := readOutside s.mem (stores s 10) (ptr s 2) sep
    simp [stateAt, State.writeReg64, State.advancePC, State.setPC, State.setMem,
      State.readReg64, RegFile.read, RegFile.write, ptr, addr, stores, saveWords, writeWords] at same ⊢
    rw [same]
    all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)
  · have access := readWords s.mem (stores s 10) (ptr s 2) e.capacityReadable
    simpa [stateAt, State.writeReg64, State.setPC, State.setMem, State.readReg64,
      RegFile.read, RegFile.write, ptr] using access

private theorem evalPrefix11 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 11) (stateAt base s 11) = stateAt base s 12 := by
  simp only [inst]
  rw [copyReg]
  simp [stateAt, State.writeReg64, State.advancePC, State.setPC, State.readReg64, RegFile.write,
    RegFile.read, ptr, addr, stores, saveWords]
  all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)

private theorem evalPrefix12 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 12) (stateAt base s 12) = stateAt base s 13 := by
  simp only [inst]
  rw [copyReg]
  simp [stateAt, State.writeReg64, State.advancePC, State.setPC, State.readReg64, RegFile.write,
    RegFile.read, ptr, addr, stores, saveWords]
  all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)

private theorem evalPrefix13 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 13) (stateAt base s 13) = stateAt base s 14 := by
  simp only [inst]
  rw [setRegAdd]
  simp [stateAt, State.writeReg64, State.advancePC, State.setPC, State.readReg64, RegFile.write,
    RegFile.read, ptr, addr, stores, saveWords]
  all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)

private theorem evalPrefix14 (base : Word) (s : State) (e : PrefixEntry base s) :
    (program base).evalInst (inst 14) (stateAt base s 14) = stateAt base s 15 := by
  change (((stateAt base s 14).writeReg64 .lr ((stateAt base s 14).pc + 4)).setPC
      ((stateAt base s 14).pc + (-0x53a8))) = _
  simp [stateAt, State.writeReg64, State.setPC, RegFile.write, addr, widthBase, stores, saveWords, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  all_goals first | rfl | bv_omega | (congr 1 <;> simp [State.setMem, BitVec.add_assoc] <;> first | rfl | bv_omega)
private theorem evalPrefix (base : Word) (s : State) (e : PrefixEntry base s)
    (i : Nat) (h : i < 15) :
    (program base).evalInst (inst i) (stateAt base s i) = stateAt base s (i + 1) := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact evalPrefix0 base s e
  · exact evalPrefix1 base s e
  · exact evalPrefix2 base s e
  · exact evalPrefix3 base s e
  · exact evalPrefix4 base s e
  · exact evalPrefix5 base s e
  · exact evalPrefix6 base s e
  · exact evalPrefix7 base s e
  · exact evalPrefix8 base s e
  · exact evalPrefix9 base s e
  · exact evalPrefix10 base s e
  · exact evalPrefix11 base s e
  · exact evalPrefix12 base s e
  · exact evalPrefix13 base s e
  · exact evalPrefix14 base s e


private theorem stateFields (base : Word) (s : State) (e : PrefixEntry base s)
    (i : Nat) (h : i < 15) :
    (stateAt base s i).pc = addr base i ∧
    (stateAt base s i).status = .Running ∧
    (stateAt base s i).mem = writeWords s.mem (stores s i) := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, e.live, rfl⟩
    simpa [stateAt, addr] using e.pc
  all_goals exact ⟨rfl, e.live, rfl⟩

private theorem loadedAt (base : Word) (s : State) (e : PrefixEntry base s)
    (i : Nat) (h : i < 15) :
    (program base).fetchMem (stateAt base s i).mem (stateAt base s i).pc = some (inst i) := by
  obtain ⟨pc, _, mem⟩ := stateFields base s e i h
  rw [mem, pc]
  have loaded : HasImage base (writeWords s.mem (stores s i)) :=
    frameImage s.mem (stores s i) e.image (frameSeparated e.codeStack)
  rw [fetch_equal.2.1 base _ ⟨i, by (change i < 100); omega⟩ loaded]
  simpa [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show i < words.length from by
    change i < 100
    omega)] using instDecodes i h

private def traceFrom (base : Word) (s : State) (i count : Nat) : List Observation :=
  (List.range' i count).map (fun j => observe (stateAt base s j) (inst j))

private theorem fetchedPrefix (base : Word) (s : State) (e : PrefixEntry base s)
    (i count : Nat) (h : i + count ≤ 15) :
    Fetched base (stateAt base s i) (traceFrom base s i count) (stateAt base s (i + count)) := by
  induction count generalizing i with
  | zero => exact .done _
  | succ count ih =>
    unfold traceFrom
    rw [List.range'_succ, List.map_cons]
    have tail := ih (i+1) (by omega)
    have index : i + 1 + count = i + (count + 1) := by omega
    rw [index] at tail
    rw [← evalPrefix base s e i (by omega)] at tail
    exact .next (stateFields base s e i (by omega)).2.1 (loadedAt base s e i (by omega)) tail

private theorem explicitTrace (base : Word) (s : State) (e : PrefixEntry base s) :
    traceFrom base s 0 15 = prefixTrace base s := by
  change observe s (inst 0) :: (traceFrom base s 1 14) = _
  have addr0 : addr base 0 = base := by simp [addr]
  have save0 : s.readReg64 .sp + 18446744073709551520#64 = saveBase s := by
    change s.sp + (-96 : Word) = saveBase s
    rw [saveBase, BitVec.sub_eq_add_neg]
  unfold prefixTrace
  rw [show observe s (inst 0) = ⟨base, [], [(saveBase s, 16)]⟩ from by
    simp [observe, inst, e.pc, save0], addr0]
  simp [traceFrom, List.range'_succ, observe, inst, stateAt, ptr, State.readReg64,
    State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write]

theorem lowerStackAligned (s : State) (h : s.sp.toNat % 16 = 0) :
    (stackBase s).toNat % 16 = 0 := by
  unfold stackBase
  rw [BitVec.toNat_sub]
  have bounded := s.sp.isLt
  change (2^64 - 176 + s.sp.toNat) % 2^64 % 16 = 0
  omega

theorem prefix_equal : PrefixExpected := by
  intro base s e
  let t := stateAt base s 15
  have fetched := fetchedPrefix base s e 0 15 (by decide)
  rw [explicitTrace base s e] at fetched
  refine ⟨t, fetched, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have frameImg : Quic.Vlen.ARM64.HasImage (widthBase base) t.mem :=
    frameImage s.mem (stores s 15) e.widthImage (frameSeparated e.widthStack)
  have inputImage : t.mem.read64 (ptr s 1) = s.mem.read64 (ptr s 1) :=
    readOutside s.mem (stores s 15) (ptr s 1) (frameSeparated (e.inputStack ⟨1, by decide⟩))
  have wFrame : apart (ptr s 1) 8 (stackBase s + 24) 8 := by
    simpa only [BitVec.add_zero] using
      subApart (e.inputStack ⟨1, by decide⟩) (i := 0) (j := 24) (m := 8) (n := 8)
        (by decide) (by decide)
  have wCode : apart (stackBase s + 24) 8 (widthBase base) 76 :=
    apartSymm (by
      simpa only [BitVec.add_zero] using
        subApart e.widthStack (i := 0) (j := 24) (m := 76) (n := 8) (by decide) (by decide))
  change Quic.Vlen.ARM64.Entry (widthBase base) (stateAt base s 15)
  refine ⟨e.live, rfl, frameImg, e.valueAligned, ?_, e.valueExtent, ?_, e.vlenExtent,
    readWords s.mem (stores s 15) (ptr s 1) e.valueReadable, ?_, ?_, ?_, ?_, ?_, lowerStackAligned s e.stackAligned⟩
  · change (stackBase s + 24).toNat % 8 = 0
    have aligned := lowerStackAligned s e.stackAligned
    rw [BitVec.toNat_add]
    change ((stackBase s).toNat + 24) % 2 ^ 64 % 8 = 0
    omega
  · change (stackBase s + 24).toNat + 8 ≤ 2 ^ 64
    have le := e.stackExtent
    have bounded := s.sp.isLt
    unfold stackBase
    rw [BitVec.toNat_add, BitVec.toNat_sub]
    change ((2 ^ 64 - 176 + s.sp.toNat) % 2 ^ 64 + 24) % 2 ^ 64 + 8 ≤ 2 ^ 64
    omega
  · change (writeWords s.mem (stores s 15)).canWrite (stackBase s + 24) 8 = true
    rw [writeWords, statePerm]
    exact e.stackWritable ⟨3, by decide⟩
  · change (t.mem.read64 (ptr s 1)).toNat < 2 ^ 62
    rw [inputImage]
    exact e.valueBound
  · intro i j hi hj
    exact wFrame i hi j hj
  · intro i j hi hj
    exact wCode i hi j hj
  · change (addr base 15).toNat % 4 = 0
    exact (e.image ⟨15, by decide⟩).1

theorem through_width_equal : ThroughWidthExpected := by
  intro base s entry
  obtain ⟨initial, execution, pre, memory, sp, input, output, link, ambient, v, identifier, capacity, result⟩ :=
    prefix_equal base s entry
  have termination := Quic.Vlen.ARM64.equal.sufficientCapacity (widthBase base) initial pre
  obtain ⟨⟨ret, trace⟩, leaf⟩ := Option.isSome_iff_exists.mp termination
  have leafMemory := Quic.Vlen.ARM64.equal.referenceOutput (widthBase base) initial pre ret trace leaf
  obtain ⟨status, pc, stack, life, _, keeps⟩ :=
    Quic.Vlen.ARM64.equal.callingConvention (widthBase base) initial pre ret trace leaf
  have inputValue : initial.mem.read64 (ptr initial 0) = s.mem.read64 (ptr s 1) := by
    rw [memory, input]
    exact readOutside s.mem (stores s 15) (ptr s 1) (frameSeparated (entry.inputStack ⟨1, by decide⟩))
  refine ⟨initial, ret, trace, execution, leaf, ?_, status, pc.trans link, stack.trans sp, life,
    (keeps 18 (by decide) (by decide) (by decide)).trans ambient,
    (keeps 19 (by decide) (by decide) (by decide)).trans v,
    (keeps 20 (by decide) (by decide) (by decide)).trans identifier,
    (keeps 21 (by decide) (by decide) (by decide)).trans capacity,
    (keeps 22 (by decide) (by decide) (by decide)).trans result, pre, input, output, link, inputValue⟩
  change ret.mem = initial.mem.write64 (ptr initial 1)
    (BitVec.ofNat 64 (Quic.Vlen.width
      (UInt64.ofBitVec (initial.mem.read64 (ptr initial 0))) pre.valueBound)) at leafMemory
  have widths : Quic.Vlen.width (UInt64.ofBitVec (initial.mem.read64 (ptr initial 0))) pre.valueBound =
      Quic.Vlen.width (UInt64.ofBitVec (s.mem.read64 (ptr s 1))) entry.valueBound := by
    unfold Quic.Vlen.width
    have args : (⟨(UInt64.ofBitVec (initial.mem.read64 (ptr initial 0))).toNat, pre.valueBound⟩ :
        EthLib.Networking.Quic.Varint) = ⟨(UInt64.ofBitVec (s.mem.read64 (ptr s 1))).toNat, entry.valueBound⟩ :=
      Fin.ext (congrArg (fun w : Word => (UInt64.ofBitVec w).toNat) inputValue)
    rw [args]
  rw [leafMemory, widths, memory, output]

end Quic.TPInt.ARM64
