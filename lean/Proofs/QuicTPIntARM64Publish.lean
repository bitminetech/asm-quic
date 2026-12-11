import Expected.QuicTPIntARM64Publish
import Proofs.QuicTPIntARM64
import Proofs.QuicCloseTimerARM64Prefix

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem storeLen (p : Program) (s : State) (w : s.mem.canWrite (ptr s 22) 8 = true) :
    p.evalInst (.str .X64 .x2 (.Offset (.gpr 22) 0)) s =
      (s.setMem (s.mem.write64 (ptr s 22) (ptr s 2))).advancePC := by
  change (if !(s.mem.canWrite (ptr s 22 + 0#64) 8) then _ else _) = _
  rw [BitVec.add_zero, w]
  simp [ptr, State.readReg64, Memory.writeSized]

private theorem addEight (p : Program) (s : State) :
    p.evalInst (.addSubImm .W64 .ADD .x0 (.gpr 22) 8 false) s =
      (s.writeReg64 .x0 (ptr s 22 + 8)).advancePC := by
  change (s.writeReg64 .x0 (AddWithCarry64 (ptr s 22) 8 false).1).advancePC = _
  have add : (AddWithCarry64 (ptr s 22) 8 false).1 = ptr s 22 + 8 := by
    change (0#65 + (8#65 + (ptr s 22).setWidth 65)).setWidth 64 = _
    bv_omega
  rw [add]

theorem publish_setup_equal : PublishSetupExpected := by
  intro base s image pc live w frame
  let q := (s.setMem (s.mem.write64 (ptr s 22) (ptr s 2))).setPC (addr base 79)
  let t := (q.writeReg64 .x0 (ptr s 22 + 8)).setPC (addr base 80)
  have i0 : decode words[78] = some (.str .X64 .x2 (.Offset (.gpr 22) 0)) := by decide +kernel
  have i1 : decode words[79] = some (.addSubImm .W64 .ADD .x0 (.gpr 22) 8 false) := by decide +kernel
  have fetched0 := (fetch_equal.2.1 base _ ⟨78, by decide⟩ image).trans i0
  have safe : HasImage base q.mem := by
    exact Quic.CloseTimer.ARM64.frameImage s.mem [(ptr s 22, ptr s 2)] image
      (by intro p h; simp at h; subst p; exact frame)
  have fetched1 := (fetch_equal.2.1 base _ ⟨79, by decide⟩ safe).trans i1
  have eval0 : (program base).evalInst (.str .X64 .x2 (.Offset (.gpr 22) 0)) s = q := by
    rw [storeLen _ _ w]
    simp [q, pc, addr, State.setMem, State.advancePC, State.setPC, BitVec.add_assoc]
  have eval1 : (program base).evalInst (.addSubImm .W64 .ADD .x0 (.gpr 22) 8 false) q = t := by
    rw [addEight]
    simp [q, t, ptr, State.readReg64, State.writeReg64, State.setMem, State.setPC, State.advancePC,
      addr, BitVec.add_assoc]
  have tail : Fetched base q [observe q (.addSubImm .W64 .ADD .x0 (.gpr 22) 8 false)] t :=
    .next live fetched1 (eval1.symm ▸ Fetched.done t)
  rw [← pc] at fetched0
  have walk : Fetched base s (observe s (.str .X64 .x2 (.Offset (.gpr 22) 0)) ::
      [observe q (.addSubImm .W64 .ADD .x0 (.gpr 22) 8 false)]) t :=
    .next live fetched0 (eval0.symm ▸ tail)
  refine ⟨t, ?_, rfl, live, rfl, rfl, rfl, ?_⟩
  · simpa [publishSetupTrace, observe, pc, q, State.setMem, State.setPC, ptr] using walk
  · intro i hi
    change i ≠ 0#5 at hi
    simp [t, q, ptr, State.readReg64, State.writeReg64, State.setMem, State.setPC,
      RegFile.read, RegFile.write, hi]

end Quic.TPInt.ARM64
