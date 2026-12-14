import Expected.QuicTPIntARM64Restore
import Proofs.QuicTPIntARM64

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private def restoreInst : Fin 8 → Instr
  | ⟨0, _⟩ => .addSubImm .W64 .ADD .sp .sp 80 false
  | ⟨1, _⟩ => .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)
  | ⟨2, _⟩ => .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)
  | ⟨3, _⟩ => .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)
  | ⟨4, _⟩ => .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)
  | ⟨5, _⟩ => .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)
  | ⟨6, _⟩ => .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)
  | _ => .ret .lr

private theorem decoded : ∀ i : Fin 8,
    decode words[92+i.val]! = some (restoreInst i) := by decide +kernel

private theorem fetchRestore {base : Word} {s : State} (i : Fin 8)
    (pc : s.pc = addr base (92+i.val)) (image : HasImage base s.mem) :
    (program base).fetchMem s.mem s.pc = some (restoreInst i) := by
  have index : 92 + i.val < words.length := by have := i.isLt; change 92 + i.val < 100; omega
  rw [pc, fetch_equal.2.1 base _ ⟨_, index⟩ image]
  have h := decoded i
  rwa [getElem!_pos words _ index] at h

private def restorePair (s : State) (a b : Reg) (address : Word) : State :=
  (s.writeReg64 a (s.mem.read64 address)).writeReg64 b (s.mem.read64 (address + 8))

private theorem readPair (p : Program) (s : State) (off : Word) (a b : Reg)
    (aligned : s.spAligned = true) (lo : s.mem.canRead (s.sp + off) 8 = true)
    (hi : s.mem.canRead (s.sp + off + 8) 8 = true) :
    p.evalInst (.ldp .W64 false a b (.Offset .sp off)) s =
      (restorePair s a b (s.sp + off)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl

private theorem readLast (p : Program) (s : State)
    (aligned : s.spAligned = true) (lo : s.mem.canRead s.sp 8 = true)
    (hi : s.mem.canRead (s.sp + 8) 8 = true) :
    p.evalInst (restoreInst 6) s =
      (restorePair (s.writeReg64 .sp (s.sp + 96)) (.gpr 29) .lr s.sp).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [lo, hi]
  rfl

private theorem step {base : Word} {s q t : State} {i : Instr} {trace : List Observation}
    (live : s.status = .Running) (fetch : (program base).fetchMem s.mem s.pc = some i)
    (ev : (program base).evalInst i s = q) (tail : Fetched base q trace t) :
    Fetched base s (observe s i :: trace) t := .next live fetch (ev.symm ▸ tail)

private theorem spAdd (p : Program) (s : State) :
    p.evalInst (restoreInst 0) s = (s.writeReg64 .sp (s.sp + 80)).advancePC := by
  change (s.writeReg64 .sp (AddWithCarry64 s.sp 80 false).1).advancePC = _
  have eq : (AddWithCarry64 s.sp 80 false).1 = s.sp + 80 := by
    change (0#65 + (80#65 + s.sp.setWidth 65)).setWidth 64 = _
    bv_omega
  rw [eq]

theorem restore_equal : RestoreExpected := by
  intro base s image pc live aligned readable
  let q := (s.writeReg64 .sp (s.sp + 80)).setPC (addr base 93)
  let q1 := (restorePair q (.gpr 27) (.gpr 28) (q.sp + 80)).setPC (addr base 94)
  let q2 := (restorePair q1 (.gpr 25) (.gpr 26) (q1.sp + 64)).setPC (addr base 95)
  let q3 := (restorePair q2 (.gpr 23) (.gpr 24) (q2.sp + 48)).setPC (addr base 96)
  let q4 := (restorePair q3 (.gpr 21) (.gpr 22) (q3.sp + 32)).setPC (addr base 97)
  let q5 := (restorePair q4 (.gpr 19) (.gpr 20) (q4.sp + 16)).setPC (addr base 98)
  let q6 := (restorePair (q5.writeReg64 .sp (q5.sp + 96)) (.gpr 29) .lr q5.sp).setPC (addr base 99)
  let t := q6.setPC (s.mem.read64 (s.sp + 88))
  have a0 : (program base).evalInst (restoreInst 0) s = q := by
    rw [spAdd]
    simp [q, pc, State.advancePC, State.setPC, State.writeReg64, addr, BitVec.add_assoc]
  have a1 : (program base).evalInst (restoreInst 1) q = q1 := by
    have lo : q.mem.canRead (q.sp + 80#64) 8 = true := by
      change s.mem.canRead (s.sp + 80#64 + 80#64) 8 = true
      rw [BitVec.add_assoc]
      exact readable 10
    have hi : q.mem.canRead (q.sp + 80#64 + 8) 8 = true := by
      change s.mem.canRead (s.sp + 80#64 + 80#64 + 8#64) 8 = true
      simp only [BitVec.add_assoc]
      exact readable 11
    change (program base).evalInst (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) q = q1
    rw [readPair _ q 80 _ _ aligned lo hi]
    simp [q1, q, restorePair, State.advancePC, State.setPC, State.writeReg64, addr, BitVec.add_assoc]
  have a2 : (program base).evalInst (restoreInst 2) q1 = q2 := by
    have lo : q1.mem.canRead (q1.sp + 64#64) 8 = true := by
      change s.mem.canRead (s.sp + 80#64 + 64#64) 8 = true
      rw [BitVec.add_assoc]
      exact readable 8
    have hi : q1.mem.canRead (q1.sp + 64#64 + 8) 8 = true := by
      change s.mem.canRead (s.sp + 80#64 + 64#64 + 8#64) 8 = true
      simp only [BitVec.add_assoc]
      exact readable 9
    change (program base).evalInst (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) q1 = q2
    rw [readPair _ q1 64 _ _ aligned lo hi]
    simp [q2, q1, restorePair, State.advancePC, State.setPC, State.writeReg64, addr, BitVec.add_assoc]
  have a3 : (program base).evalInst (restoreInst 3) q2 = q3 := by
    have lo : q2.mem.canRead (q2.sp + 48#64) 8 = true := by
      change s.mem.canRead (s.sp + 80#64 + 48#64) 8 = true
      rw [BitVec.add_assoc]
      exact readable 6
    have hi : q2.mem.canRead (q2.sp + 48#64 + 8) 8 = true := by
      change s.mem.canRead (s.sp + 80#64 + 48#64 + 8#64) 8 = true
      simp only [BitVec.add_assoc]
      exact readable 7
    change (program base).evalInst (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) q2 = q3
    rw [readPair _ q2 48 _ _ aligned lo hi]
    simp [q3, q2, restorePair, State.advancePC, State.setPC, State.writeReg64, addr, BitVec.add_assoc]
  have a4 : (program base).evalInst (restoreInst 4) q3 = q4 := by
    have lo : q3.mem.canRead (q3.sp + 32#64) 8 = true := by
      change s.mem.canRead (s.sp + 80#64 + 32#64) 8 = true
      rw [BitVec.add_assoc]
      exact readable 4
    have hi : q3.mem.canRead (q3.sp + 32#64 + 8) 8 = true := by
      change s.mem.canRead (s.sp + 80#64 + 32#64 + 8#64) 8 = true
      simp only [BitVec.add_assoc]
      exact readable 5
    change (program base).evalInst (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) q3 = q4
    rw [readPair _ q3 32 _ _ aligned lo hi]
    simp [q4, q3, restorePair, State.advancePC, State.setPC, State.writeReg64, addr, BitVec.add_assoc]
  have a5 : (program base).evalInst (restoreInst 5) q4 = q5 := by
    have lo : q4.mem.canRead (q4.sp + 16#64) 8 = true := by
      change s.mem.canRead (s.sp + 80#64 + 16#64) 8 = true
      rw [BitVec.add_assoc]
      exact readable 2
    have hi : q4.mem.canRead (q4.sp + 16#64 + 8) 8 = true := by
      change s.mem.canRead (s.sp + 80#64 + 16#64 + 8#64) 8 = true
      simp only [BitVec.add_assoc]
      exact readable 3
    change (program base).evalInst (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) q4 = q5
    rw [readPair _ q4 16 _ _ aligned lo hi]
    simp [q5, q4, restorePair, State.advancePC, State.setPC, State.writeReg64, addr, BitVec.add_assoc]
  have a6 : (program base).evalInst (restoreInst 6) q5 = q6 := by
    have lo : q5.mem.canRead (q5.sp) 8 = true := by
      change s.mem.canRead (s.sp + 80#64) 8 = true
      exact readable 0
    have hi : q5.mem.canRead (q5.sp + 8) 8 = true := by
      change s.mem.canRead (s.sp + 80#64  + 8#64) 8 = true
      simp only [BitVec.add_assoc]
      exact readable 1
    rw [readLast _ q5 aligned lo hi]
    simp [q6, q5, restorePair, State.advancePC, State.setPC, State.writeReg64, addr, BitVec.add_assoc]
  have a7 : (program base).evalInst (restoreInst 7) q6 = t := by
    change q6.setPC (q6.readReg64 .lr) = t
    simp [t, q6, q5, q4, q3, q2, q1, q, restorePair, State.setPC, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
  have walk := step live (fetchRestore 0 pc image) a0
    (step live (fetchRestore 1 (s := q) rfl image) a1
      (step live (fetchRestore 2 (s := q1) rfl image) a2
        (step live (fetchRestore 3 (s := q2) rfl image) a3
          (step live (fetchRestore 4 (s := q3) rfl image) a4
            (step live (fetchRestore 5 (s := q4) rfl image) a5
              (step live (fetchRestore 6 (s := q5) rfl image) a6
                (step live (fetchRestore 7 (s := q6) rfl image) a7 (Fetched.done (base := base) t))))))))
  refine ⟨t, ?_, rfl, live, ?_, rfl, rfl, rfl, ?_⟩
  · simpa [restoreTrace, restoreInst, observe, pc, q6, q5, q4, q3, q2, q1, q, restorePair,
      State.setPC, State.writeReg64, State.readReg64, BitVec.add_assoc] using walk
  · simp [t, q6, q5, q4, q3, q2, q1, q, restorePair, State.setPC, State.writeReg64,
      BitVec.add_assoc]
  · intro i hlo hhi
    have indices : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨
      i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases indices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [t, q6, q5, q4, q3, q2, q1, q, restorePair, restoreOffset, ptr, State.setPC,
        State.writeReg64, State.readReg64, RegFile.read, RegFile.write, BitVec.add_assoc]

end Quic.TPInt.ARM64
