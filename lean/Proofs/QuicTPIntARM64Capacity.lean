import Expected.QuicTPIntARM64Capacity
import Proofs.QuicTPIntARM64

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private def capacityInst : Fin 4 → Instr
  | ⟨0, _⟩ => .addSubShift .W64 .SUB .x2 .x0 .x1 .LSL 0
  | ⟨1, _⟩ => .moveWide .W64 .MOVZ .x0 1 0
  | ⟨2, _⟩ => .addSubShift .W64 .SUBS .xzr (.gpr 21) .x2 .LSL 0
  | _ => .bCond .CC 60

private theorem capacityDecoded : ∀ i : Fin 4,
    decode words[74+i.val]! = some (capacityInst i) := by decide +kernel

private theorem fetchCapacity {base : Word} {s : State} (i : Fin 4)
    (pc : s.pc = addr base (74+i.val)) (image : HasImage base s.mem) :
    (program base).fetchMem s.mem s.pc = some (capacityInst i) := by
  have index : 74 + i.val < words.length := by have := i.isLt; change 74 + i.val < 100; omega
  rw [pc, fetch_equal.2.1 base _ ⟨_, index⟩ image]
  have decoded := capacityDecoded i
  rwa [getElem!_pos words _ index] at decoded

private theorem subtract (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  bv_omega

private def flags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

private theorem carry (a b : Word) : (flags a b).c = decide (b.toNat ≤ a.toNat) := by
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

private theorem subtractStep (p : Program) (s : State) :
    p.evalInst (capacityInst 0) s =
      (s.writeReg64 .x2 (stagedLength s)).advancePC := by
  simp [capacityInst, stagedLength, Program.evalInst, execInstWithSvc, execAddSubShift,
    evalAddSub, shiftVal, shift64, State.readReg, State.writeReg, ptr, subtract]

private theorem compareStep (p : Program) (s : State) :
    p.evalInst (capacityInst 2) s = (s.setPState (flags (ptr s 21) (ptr s 2))).advancePC := by
  simp [capacityInst, Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal,
    shift64, flags, State.readReg, State.writeReg, State.writeReg64, State.setPState, ptr]

private theorem explicit {base : Word} {s q t : State} {i : Instr} {trace : List Observation}
    (live : s.status = .Running) (fetch : (program base).fetchMem s.mem s.pc = some i)
    (ev : (program base).evalInst i s = q) (tail : Fetched base q trace t) :
    Fetched base s (observe s i :: trace) t := .next live fetch (ev.symm ▸ tail)

theorem capacity_equal : CapacityExpected := by
  intro base s image pc live
  let n := stagedLength s
  let q := (s.writeReg64 .x2 n).setPC (addr base 75)
  let r := (q.writeReg64 .x0 1).setPC (addr base 76)
  let u := (r.setPState (flags (ptr s 21) n)).setPC (addr base 77)
  let t := u.setPC (addr base (if (ptr s 21).toNat < n.toNat then 92 else 78))
  have sub : (program base).evalInst (capacityInst 0) s = q := by
    rw [subtractStep]
    simp [q, n, State.advancePC, State.setPC, State.writeReg64, addr, pc, BitVec.add_assoc]
  have one : (program base).evalInst (capacityInst 1) q = r := by
    change (q.writeReg64 .x0 1).advancePC = r
    simp [r, q, State.advancePC, State.setPC, State.writeReg64, addr, BitVec.add_assoc]
  have cmp : (program base).evalInst (capacityInst 2) r = u := by
    rw [compareStep]
    simp [u, r, q, ptr, State.readReg64, State.advancePC, State.setPC, State.writeReg64,
      State.setPState, addr, BitVec.add_assoc, RegFile.read, RegFile.write]
  have branch : (program base).evalInst (capacityInst 3) u = t := by
    change (if ConditionHolds .CC u.pstate then u.setPC (u.pc + 60#64) else u.advancePC) = t
    by_cases enough : n.toNat ≤ (ptr s 21#5).toNat
    · have no := Nat.not_lt.mpr enough
      simp [ConditionHolds, carry, enough, no, u, t, State.setPState, State.setPC, State.advancePC,
        addr, BitVec.add_assoc]
    · have yes := Nat.lt_of_not_ge enough
      simp [ConditionHolds, carry, enough, yes, u, t, State.setPState, State.setPC, State.advancePC,
        addr, BitVec.add_assoc]
  have a := fetchCapacity 0 pc image
  have b := fetchCapacity 1 (s := q) rfl image
  have c := fetchCapacity 2 (s := r) rfl image
  have d := fetchCapacity 3 (s := u) rfl image
  have walk := explicit live a sub (explicit live b one
    (explicit live c cmp (explicit live d branch (Fetched.done (base := base) t))))
  refine ⟨t, ?_, rfl, live, rfl, rfl, rfl, rfl, ?_⟩
  · simpa [capacityTrace, capacityInst, observe, q, r, u, State.setPC, pc] using walk
  · intro i zero two
    change i ≠ 0#5 at zero
    change i ≠ 2#5 at two
    simp [t, u, r, q, ptr, State.readReg64, State.setPC, State.setPState, State.writeReg64,
      RegFile.read, RegFile.write, zero, two]

end Quic.TPInt.ARM64
