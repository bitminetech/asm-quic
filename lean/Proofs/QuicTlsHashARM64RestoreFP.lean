import Proofs.QuicTlsHashARM64EntryFrame
import Proofs.QuicTlsHashARM64SaveFP
namespace Quic.TlsHash.ARM64
open Arm64

theorem restore_frame_pointer (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canRead (s.sp + BitVec.ofNat 64 (8*n)) 8 = true) :
    (restoreFull base s).readReg64 (.gpr 29) = s.mem.read64 s.sp := by
  let r := restoreFive base s
  have first := five_restore base s aligned grants
  change r.readReg64 .x0 = _ ∧ r.mem = _ ∧ r.sp = _ ∧ r.status = _ ∧ r.pc = _ at first
  obtain ⟨x, mem, sp, st, pc⟩ := first
  have align : r.spAligned = true := by simpa [State.spAligned, sp] using aligned
  have left : r.mem.canRead r.sp 8 = true := by simpa [mem, sp] using grants 0 (by decide)
  have right : r.mem.canRead (r.sp + 8) 8 = true := by simpa [mem, sp] using grants 1 (by decide)
  have last := last_pair_keeps base r align left right
  have h := last.2.2.2.2.2.1
  change ((program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) r).readReg64 (.gpr 29) = r.mem.read64 r.sp at h
  change ((program base).evalInst (.ret .lr) ((program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) r)).readReg64 (.gpr 29) = _
  rw [return_instruction]
  simpa [State.setPC, mem, sp] using h

theorem caller_frame_pointer_after_crypto (base delta : BitVec 64) (s t : State)
    (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (frame : RestoreReady base (savePrologue base s))
    (separate : FrameSeparated base (savePrologue base s))
    (post : ShaReturn (relocatedCall base delta (savePrologue base s)) t) :
    (restoreFull base t).readReg64 (.gpr 29) = s.readReg64 (.gpr 29) := by
  let mid := savePrologue base s
  have ⟨al, access, _⟩ := restore_ready_after_crypto base delta mid t frame separate post
  have cells := callee_cells base delta mid t post
  have tsp : t.sp = mid.sp := by
    have k := post.2.1
    rw [relocated_shape] at k
    simpa [staged, State.advancePC, State.setPC, State.writeReg64] using k
  have stack : t.mem.read64 t.sp = mid.mem.read64 mid.sp := by
    rw [tsp]
    apply read64_agrees
    intro i hi
    apply cells
    simpa using separate.stack 0 (by decide) i hi
  exact (restore_frame_pointer base t al access).trans (stack.trans (save_prologue_fp base s aligned frameAligned grants).2.1)
end Quic.TlsHash.ARM64
