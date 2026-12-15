import Proofs.QuicV2ARM64FirstLeaf
import Proofs.QuicV2ARM64Reject

namespace Quic.V2.ARM64
open Arm64

/-- Once the prologue has saved the frame, a short first varint takes the
checked first leaf and early return path without any further memory writes. -/
theorem first_truncated (base : Word) (s : State) (e : FirstLeafEntry base s)
    (saves : ∀ r off, (r, off) ∈ savedRegisters → s.mem.canRead (s.sp + off) 8 = true)
    (aligned : s.spAligned = true)
    (short : ¬ (s.mem.read64 (s.readReg64 (.gpr 1)) ≠ 0 ∧
      Quic.Vget.width (s.mem.read64 (s.readReg64 (.gpr 1))) s.mem.read8
        (s.readReg64 (.gpr 0)) ≤ (s.mem.read64 (s.readReg64 (.gpr 1))).toNat)) :
    ∃ q t u,
      Quic.Vget.ARM64.Fetched (program base) s
        (firstCallTrace base s ++ Quic.Vget.ARM64.expectedTrace (base - 57008) q) t ∧
      FetchedReturn (program base) t (rejectTrace base s.sp) u ∧
      u.pc = s.mem.read64 (s.sp + 8) ∧ u.status = .Running ∧ u.mem = s.mem ∧
      u.sp = s.sp + 144 ∧ u.readReg64 (.gpr 0) = 2 ∧
      (∀ r off, (r, off) ∈ savedRegisters → u.readReg64 (.gpr r) = s.mem.read64 (s.sp + off)) := by
  obtain ⟨q, t, _, _, _, _, _, _, _, _, _, steps, resume, running, stack, status, mem, _, _, _⟩ :=
    first_leaf_fetched base s e
  have cases := Quic.Vget.reference_cases
    (s.mem.read64 (s.readReg64 (.gpr 1))) s.mem.read8 (s.readReg64 (.gpr 0)) s.mem
    (fun width value => (s.mem.write64 (s.sp + 112) width).write64
      (Quic.Vget.relativeAddress (s.sp + 112) 8) value)
  dsimp only at cases
  rw [cases.1, if_neg short] at status
  rw [cases.2, if_neg short] at mem
  have reject : RejectEntry base t := by
    refine ⟨running, ?_, ?_, ?_⟩
    · simpa only [State.spAligned, stack] using aligned
    · simpa only [mem] using e.image
    · simpa only [mem, stack] using saves
  obtain ⟨u, _, finish, pc, running', restoredMem, restoredSP, rejection, saved⟩ :=
    reject_fetched base t reject resume status
  refine ⟨q, t, u, steps, ?_, ?_, running', restoredMem.trans mem, ?_, rejection, ?_⟩
  · simpa only [stack] using finish
  · simpa only [mem, stack] using pc
  · simpa only [stack] using restoredSP
  · simpa only [mem, stack] using saved

#print axioms first_truncated

end Quic.V2.ARM64
