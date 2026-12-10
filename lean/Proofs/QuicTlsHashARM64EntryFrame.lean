import Proofs.QuicTlsHashARM64EntryPost
import Proofs.QuicTlsHashARM64EntryImages
import Proofs.QuicTlsHashARM64SaveOutside
namespace Quic.TlsHash.ARM64
open Arm64

theorem caller_frame_after_crypto (base delta : BitVec 64) (s t : State)
    (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (frame : RestoreReady base (savePrologue base s))
    (separate : FrameSeparated base (savePrologue base s))
    (post : ShaReturn (relocatedCall base delta (savePrologue base s)) t)
    (a : BitVec 64) (outsideFrame : ∀ j < 96, a ≠ s.sp - 96 + BitVec.ofNat 64 j)
    (outsideWrites : OutOfWrites (savePrologue base s) a) :
    (restoreFull base t).mem.cells a = s.mem.cells a := by
  have ⟨al, access, _⟩ := restore_ready_after_crypto base delta (savePrologue base s) t frame separate post
  have ret := full_restore base t al access
  have cell := callee_cells base delta (savePrologue base s) t post a outsideWrites
  have orig := save_prologue_outside base s a aligned frameAligned grants outsideFrame
  rw [ret.2.1, cell, orig]

theorem caller_status_after_crypto (base delta : BitVec 64) (s t : State)
    (frame : RestoreReady base s) (separate : FrameSeparated base s)
    (post : ShaReturn (relocatedCall base delta s) t) :
    (restoreFull base t).status = .Running := by
  have ⟨al, access, _⟩ := restore_ready_after_crypto base delta s t frame separate post
  exact (full_restore base t al access).2.2.2.1.trans post.2.2.1
end Quic.TlsHash.ARM64
