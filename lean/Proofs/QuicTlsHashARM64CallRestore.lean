import Proofs.QuicTlsHashARM64Callee
import Proofs.QuicTlsHashARM64Restore
namespace Quic.TlsHash.ARM64
open Arm64
theorem call_restore_conditional (run : State → State → Prop) (base delta : BitVec 64)
    (s : State) (layout : TlsLayout s) (pc : s.pc = base + 28)
    (image : CallImage base delta s.mem) (contract : ShaContract run (base + 36 + delta))
    (frame : ∀ t, ShaReturn (relocatedCall base delta s) t → RestoreReady base t) :
    ∃ t, Steps (program base) s (relocatedCall base delta s) ∧
      run (relocatedCall base delta s) t ∧
      Steps (program base) t (restoreFull base t) ∧
      (restoreFull base t).pc = t.mem.read64 (t.sp + 8) ∧
      (restoreFull base t).sp = t.sp + 96 ∧
      (restoreFull base t).readReg64 .x0 = 0 ∧
      ∀ i, i < 32 → UInt8.ofNat ((restoreFull base t).mem.read8
        (s.readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat =
        (digest s.mem (s.readReg64 .x0 + 704 + 24)
          (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat).toList[i]! := by
  have ready := layout_satisfies s layout
  have pre := relocated_preconditions base delta s ready
  have target := (relocated_target base delta s pc).1
  obtain ⟨t, run, post⟩ := contract _ target pre
  have before := call_steps base delta s layout.running pc image
  have ⟨aligned, grants, loaded⟩ := frame t post
  have here : t.pc = base + 40 := post.1.trans (relocated_target base delta s pc).2.1
  have after := restore_steps base t aligned grants post.2.2.1 here loaded
  have out := full_restore base t aligned grants
  obtain ⟨zero, hash⟩ := crypto_result base delta s t post
  refine ⟨t, before, run, after, out.2.2.2.2, out.2.2.1, out.1.trans zero, ?_⟩
  intro i bound
  rw [out.2.1]
  exact hash i bound
end Quic.TlsHash.ARM64
