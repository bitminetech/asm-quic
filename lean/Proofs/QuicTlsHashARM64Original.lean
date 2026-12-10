import Proofs.QuicTlsHashARM64EntryReturn
import Proofs.QuicTlsHashARM64SaveOutside
namespace Quic.TlsHash.ARM64
open Arm64

theorem digest_before_prologue (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (layout : TlsLayout (savePrologue base s))
    (separate : ∀ i < 7464, ∀ j < 96,
      s.readReg64 .x0 + 704 + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j) :
    let mid := savePrologue base s
    digest mid.mem (mid.readReg64 .x0 + 704 + 24)
        (mid.mem.read64 (mid.readReg64 .x0 + 704 + 16)).toNat =
      digest s.mem (s.readReg64 .x0 + 704 + 24)
        (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat := by
  let mid := savePrologue base s
  have pre := save_prologue base s aligned frameAligned grants
  have x : mid.readReg64 .x0 = s.readReg64 .x0 := pre.2.2.1
  have cells : ∀ i < 7464, mid.mem.cells (s.readReg64 .x0 + 704 + BitVec.ofNat 64 i) =
      s.mem.cells (s.readReg64 .x0 + 704 + BitVec.ofNat 64 i) := by
    intro i hi
    exact save_prologue_outside base s _ aligned frameAligned grants (fun j hj => separate i hi j hj)
  have count : mid.mem.read64 (s.readReg64 .x0 + 704 + 16) =
      s.mem.read64 (s.readReg64 .x0 + 704 + 16) := by
    apply read64_agrees
    intro i hi
    have e := cells (16+i) (by omega)
    simp only [BitVec.ofNat_add, BitVec.add_assoc] at e
    change mid.mem.cells (s.readReg64 .x0 + (704#64 + (16#64 + BitVec.ofNat 64 i))) = s.mem.cells (s.readReg64 .x0 + (704#64 + (16#64 + BitVec.ofNat 64 i))) at e
    rw [← BitVec.add_assoc (704#64) (16#64) (BitVec.ofNat 64 i)] at e
    simpa [BitVec.add_assoc] using e
  have size : (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat ≤ 7440 := by
    have h := layout.count
    rw [x, count] at h
    exact h
  change digest mid.mem (mid.readReg64 .x0 + 704 + 24)
    (mid.mem.read64 (mid.readReg64 .x0 + 704 + 16)).toNat = _
  rw [x, count]
  unfold digest
  congr 1
  apply bytes_agree
  intro i hi
  have e := cells (24+i) (by omega)
  simp only [BitVec.ofNat_add, BitVec.add_assoc] at e
  change mid.mem.cells (s.readReg64 .x0 + (704#64 + (24#64 + BitVec.ofNat 64 i))) = s.mem.cells (s.readReg64 .x0 + (704#64 + (24#64 + BitVec.ofNat 64 i))) at e
  rw [← BitVec.add_assoc (704#64) (24#64) (BitVec.ofNat 64 i)] at e
  simpa [BitVec.add_assoc] using e

theorem entry_to_original_digest (run : State → State → Prop) (base delta : BitVec 64)
    (s : State) (aligned : s.spAligned = true)
    (frameAligned : ((s.writeReg64 .sp (s.sp - 96)).spAligned) = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canWrite (s.sp - 96 + BitVec.ofNat 64 (8*n)) 8 = true)
    (running : s.status = .Running) (pc : s.pc = base) (saveImage : SaveImage base s.mem)
    (codeSeparate : ∀ i < 28, ∀ j < 96, base + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j)
    (layout : TlsLayout (savePrologue base s))
    (callImage : CallImage base delta (savePrologue base s).mem)
    (frame : RestoreReady base (savePrologue base s))
    (separate : FrameSeparated base (savePrologue base s))
    (transcriptSeparate : ∀ i < 7464, ∀ j < 96,
      s.readReg64 .x0 + 704 + BitVec.ofNat 64 i ≠ s.sp - 96 + BitVec.ofNat 64 j)
    (contract : ShaContract run (base + 36 + delta)) :
    ∃ t, Steps (program base) s (savePrologue base s) ∧
      Steps (program base) (savePrologue base s) (relocatedCall base delta (savePrologue base s)) ∧
      run (relocatedCall base delta (savePrologue base s)) t ∧
      Steps (program base) t (restoreFull base t) ∧
      (restoreFull base t).pc = s.readReg64 .lr ∧ (restoreFull base t).sp = s.sp ∧
      (restoreFull base t).readReg64 .x0 = 0 ∧
      ∀ i, i < 32 → UInt8.ofNat ((restoreFull base t).mem.read8
        (s.readReg64 .x0 + 616 + BitVec.ofNat 64 i)).toNat =
        (digest s.mem (s.readReg64 .x0 + 704 + 24)
          (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat).toList[i]! := by
  have input := digest_before_prologue base s aligned frameAligned grants layout transcriptSeparate
  have x := (save_prologue base s aligned frameAligned grants).2.2.1
  obtain ⟨t, prologue, call, crypto, suffix, ret, sp, status, hash⟩ :=
    entry_to_return_conditional run base delta s aligned frameAligned grants running pc saveImage
      codeSeparate layout callImage frame separate contract
  refine ⟨t, prologue, call, crypto, suffix, ret, sp, status, ?_⟩
  intro i bound
  have h := hash i bound
  rw [input, x] at h
  exact h
end Quic.TlsHash.ARM64
