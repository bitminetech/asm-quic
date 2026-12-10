import Proofs.QuicTlsHashARM64EntryReturn
namespace Quic.TlsHash.ARM64
open Arm64

theorem entry_to_return_from_post (run : State → State → Prop) (base delta : BitVec 64)
    (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (running : s.status = .Running) (pc : s.pc = base) (saveImage : SaveImage base s.mem)
    (codeSeparate : ∀ i < 28, ∀ j < 96, base + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j)
    (layout : TlsLayout (savePrologue base s))
    (callImage : CallImage base delta (savePrologue base s).mem)
    (frame : RestoreReady base (savePrologue base s))
    (separate : FrameSeparated base (savePrologue base s))
    (resume : ∃ t, run (relocatedCall base delta (savePrologue base s)) t ∧
      ShaReturn (relocatedCall base delta (savePrologue base s)) t) :
    ∃ t, Steps (program base) s (savePrologue base s) ∧
      Steps (program base) (savePrologue base s) (relocatedCall base delta (savePrologue base s)) ∧
      run (relocatedCall base delta (savePrologue base s)) t ∧
      ShaReturn (relocatedCall base delta (savePrologue base s)) t ∧
      Steps (program base) t (restoreFull base t) ∧
      (restoreFull base t).pc = s.readReg64 .lr ∧ (restoreFull base t).sp = s.sp ∧
      (restoreFull base t).readReg64 .x0 = 0 ∧
      ∀ i, i < 32 → UInt8.ofNat ((restoreFull base t).mem.read8
        ((savePrologue base s).readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat =
        (digest (savePrologue base s).mem ((savePrologue base s).readReg64 .x0 + 704 + 24)
          ((savePrologue base s).mem.read64 ((savePrologue base s).readReg64 .x0 + 704 + 16)).toNat).toList[i]! := by
  let mid := savePrologue base s
  have pre := save_prologue base s aligned frameAligned grants
  change mid.sp = _ ∧ mid.mem.read64 (mid.sp + 8) = _ ∧ mid.readReg64 .x0 = _ ∧ _ at pre
  have midpc : mid.pc = base + 28 := by rw [pre.2.2.2.2, pc]
  have first := save_prologue_steps base s aligned frameAligned grants running pc saveImage codeSeparate
  obtain ⟨t, exec, post⟩ := resume
  have call := call_steps base delta mid layout.running midpc callImage
  have ⟨al, access, loaded⟩ := restore_ready_after_crypto base delta mid t frame separate post
  have retpc : t.pc = base + 40 := post.1.trans (relocated_target base delta mid midpc).2.1
  have rest := restore_steps base t al access post.2.2.1 retpc loaded
  have out := full_restore base t al access
  obtain ⟨zero, hash⟩ := crypto_result base delta mid t post
  have link := callee_saved_lr base delta mid t separate post
  have tsp : t.sp = mid.sp := by
    have k := post.2.1
    rw [relocated_shape] at k
    simpa [staged, State.advancePC, State.setPC, State.writeReg64] using k
  refine ⟨t, first, call, exec, post, rest, out.2.2.2.2.trans (link.trans pre.2.1), ?_, out.1.trans zero, ?_⟩
  · rw [out.2.2.1, tsp, pre.1]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro i bound
    rw [out.2.1]
    exact hash i bound
theorem entry_to_return_with_post (run : State → State → Prop) (base delta : BitVec 64)
    (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (running : s.status = .Running) (pc : s.pc = base) (saveImage : SaveImage base s.mem)
    (codeSeparate : ∀ i < 28, ∀ j < 96, base + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j)
    (layout : TlsLayout (savePrologue base s))
    (callImage : CallImage base delta (savePrologue base s).mem)
    (frame : RestoreReady base (savePrologue base s))
    (separate : FrameSeparated base (savePrologue base s))
    (contract : ShaContract run (base + 36 + delta)) :
    ∃ t, Steps (program base) s (savePrologue base s) ∧
      Steps (program base) (savePrologue base s) (relocatedCall base delta (savePrologue base s)) ∧
      run (relocatedCall base delta (savePrologue base s)) t ∧
      ShaReturn (relocatedCall base delta (savePrologue base s)) t ∧
      Steps (program base) t (restoreFull base t) ∧
      (restoreFull base t).pc = s.readReg64 .lr ∧ (restoreFull base t).sp = s.sp ∧
      (restoreFull base t).readReg64 .x0 = 0 ∧
      ∀ i, i < 32 → UInt8.ofNat ((restoreFull base t).mem.read8
        ((savePrologue base s).readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat =
        (digest (savePrologue base s).mem ((savePrologue base s).readReg64 .x0 + 704 + 24)
          ((savePrologue base s).mem.read64 ((savePrologue base s).readReg64 .x0 + 704 + 16)).toNat).toList[i]! := by
  have pre := save_prologue base s aligned frameAligned grants
  have midpc : (savePrologue base s).pc = base + 28 := by
    rw [pre.2.2.2.2, pc]
  have target := (relocated_target base delta (savePrologue base s) midpc).1
  exact entry_to_return_from_post run base delta s aligned frameAligned grants running pc saveImage
    codeSeparate layout callImage frame separate
    (contract _ target (relocated_preconditions base delta _ (layout_satisfies _ layout)))

end Quic.TlsHash.ARM64
