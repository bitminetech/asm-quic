import Expected.QuicTlsHashEndToEnd
import Proofs.QuicTlsHashCalleeImage
import Proofs.QuicTlsHashARM64Trace
import Proofs.QuicTlsHashX86_64Trace
import Proofs.QuicTlsHashRISCV64Trace

namespace Quic.TlsHash.LinkedProfiles

private theorem arm64_ready_and_public (os : OS) (slide : Address) (s : Arm64.State)
    (entry : Arm64Entry os slide s) :
    let base := slide + arm64Entry os
    let delta := arm64Delta os
    let entered := ARM64.expectedCall base delta (ARM64.savePrologue base s)
    Arm64Ready os slide entered ∧
    arm64Call entered = ⟨s.readReg64 .x0 + 704, s.readReg64 .x0 + 616, s.sp - 96, base + 40,
      (s.mem.read64 (s.readReg64 .x0 + 704 + 16)).toNat⟩ := by
  let base := slide + arm64Entry os
  let delta := arm64Delta os
  let mid := ARM64.savePrologue base s
  let entered := ARM64.relocatedCall base delta mid
  change Arm64Ready os slide entered ∧ _
  have saved := ARM64.save_prologue base s entry.1.aligned entry.1.frameAligned entry.1.grants
  have layout := ARM64.prologue_tls_layout base s entry.1.aligned entry.1.frameAligned entry.1.grants
    entry.1.transcriptSeparate entry.1.layout
  have pc : mid.pc = base + 28 := by
    change (ARM64.savePrologue base s).pc = _
    rw [saved.2.2.2.2, entry.1.pc]
  have call := ARM64.relocated_target base delta mid pc
  refine ⟨⟨call.1.trans (arm64_target os slide),
    arm64_callee_loaded os slide s entry.1 entry.2.1 entry.2.2,
    ARM64.relocated_preconditions base delta mid (ARM64.layout_satisfies mid layout)⟩, ?_⟩
  have stack : entered.sp = mid.sp := by
    unfold entered
    rw [ARM64.relocated_shape]
    rfl
  have mem : entered.mem = mid.mem := by
    unfold entered
    rw [ARM64.relocated_shape]
    rfl
  have header := ARM64.prologue_header base s entry.1.aligned entry.1.frameAligned entry.1.grants
    entry.1.transcriptSeparate 16 (by decide)
  change mid.mem.read64 (s.readReg64 .x0 + 704 + 16) = _ at header
  change arm64Call entered =
    ⟨s.readReg64 .x0 + 704, s.readReg64 .x0 + 616, s.sp - 96, base + 40, _⟩
  unfold arm64Call
  dsimp only
  rw [call.2.2.1, call.2.2.2, call.2.1, stack, mem, saved.1, saved.2.2.1, header]
  rfl

private theorem x86_ready_and_public (os : OS) (slide : Address) (s : X86.Cpu)
    (entry : X86Entry os slide s) :
    let profile := x86Profile os
    let base := slide + x86Entry os
    let entered := X86_64.entered profile s
    X86Ready os slide entered ∧
    x86Call entered = ⟨s.regs.rdi + 704, s.regs.rdi + 616, s.regs.rsp - 96, base + 33,
      (s.mem.readSize .q (s.regs.rdi + 704 + 16)).toNat⟩ := by
  let profile := x86Profile os
  let entered := X86_64.entered profile s
  change X86Ready os slide entered ∧ _
  have pc : entered.rip = slide + x86Callee os := by
    change X86_64.target profile s.rip = _
    rw [entry.1.pc, x86_target]
  refine ⟨⟨pc, x86_callee_loaded os slide s entry.1 entry.2.1 entry.2.2, X86_64.entered_layout entry.1⟩, ?_⟩
  have resume : entered.mem.readSize .q entered.regs.rsp = s.rip + 33 :=
    X86_64.callee_return_slot (link := profile) s
  have header := X86_64.header_read entry.1 16 (by decide)
  change entered.mem.readSize .q (s.regs.rdi + 704 + 16) = _ at header
  unfold x86Call
  change (⟨s.regs.rdi + 704, s.regs.rdi + 616, s.regs.rsp - 96,
    entered.mem.readSize .q entered.regs.rsp,
    (entered.mem.readSize .q (s.regs.rdi + 704 + 16)).toNat⟩ : PublicCall) = _
  rw [resume, header, entry.1.pc]
  rfl

open Quic.RISCV64.LinuxRAM in
private theorem riscv_ready_and_public (p : RISCV64.Placement) (slide : Address) (s : RAMMachine)
    (entry : RISCVEntry p slide s) :
    let base := slide + riscvEntry
    let entered := RISCV64.entered (profile := .linux) p s base
    RISCVReady p slide entered ∧
    riscvCall p entered = ⟨RISCV64.tlsPointer s + 704, RISCV64.tlsPointer s + 616, RISCV64.frameBase s, base + 40,
      (mappedBytes (RISCV64.view p s) (RISCV64.tlsPointer s + 704 + 16) 8).toNat⟩ := by
  let base := slide + riscvEntry
  let entered := RISCV64.entered (profile := .linux) p s base
  change RISCVReady p slide entered ∧ _
  have pc : entered.regs.get? .PC = some (slide + riscvCallee) := by
    unfold entered RISCV64.entered
    rw [read_put, riscv_target]
  refine ⟨⟨pc, riscv_callee_loaded p slide s entry.1 entry.2.1 entry.2.2, RISCV64.entered_layout entry.1⟩, ?_⟩
  have header := RISCV64.header_read entry.1 16 (by decide)
  change riscvCall p entered = _
  unfold riscvCall RISCV64.tlsPointer RISCV64.stackPointer RISCV64.link
  rw [RISCV64.entered_input, RISCV64.entered_output, RISCV64.entered_sp, RISCV64.entered_link]
  change (⟨RISCV64.tlsPointer s + 704, RISCV64.tlsPointer s + 616, RISCV64.frameBase s, base + 40,
    (mappedBytes (RISCV64.view p entered) (RISCV64.tlsPointer s + 704 + 16) 8).toNat⟩ : PublicCall) = _
  change mappedBytes (RISCV64.view p entered) (RISCV64.tlsPointer s + 704 + 16) 8 = _ at header
  rw [header]
  rfl

private theorem arm64_end_to_end : Arm64EndToEnd := by
  intro os slide exec contract a b ea eb same lengths
  obtain ⟨ra, ka⟩ := arm64_ready_and_public os slide a ea
  obtain ⟨rb, kb⟩ := arm64_ready_and_public os slide b eb
  let base := slide + arm64Entry os
  let delta := arm64Delta os
  have sameCall : arm64Call (ARM64.expectedCall base delta (ARM64.savePrologue base a)) =
      arm64Call (ARM64.expectedCall base delta (ARM64.savePrologue base b)) := by
    dsimp only [base, delta]
    rw [ka, kb, lengths, same.2.1, same.2.2.1]
  constructor
  · obtain ⟨ta, a', xa⟩ := contract.finishes _ ra
    obtain ⟨tb, b', xb⟩ := contract.finishes _ rb
    have crypto := contract.trace_eq _ _ _ _ _ _ ra rb sameCall xa xb
    subst tb
    obtain ⟨pre, post, pn, qn, pA, pB, qA, qB⟩ := ARM64.caller_trace _ _ a b ea.1 eb.1 same a' b'
      (contract.result _ _ _ ra xa) (contract.result _ _ _ rb xb)
    exact ⟨pre, ta, post, ⟨_, a', pA, pn, ra, xa, qA, qn⟩, ⟨_, b', pB, pn, rb, xb, qB, qn⟩⟩

  · intro preA cryptoA postA preB cryptoB postB runA runB
    obtain ⟨enterA, a', aPrefix, pnA, readyA, xa, aSuffix, qnA⟩ := runA
    obtain ⟨enterB, b', bPrefix, pnB, readyB, xb, bSuffix, qnB⟩ := runB
    have aEntry := aPrefix.deterministic (ARM64.observed_entry base delta a ea.1) pnA
    have bEntry := bPrefix.deterministic (ARM64.observed_entry base delta b eb.1) pnB
    obtain ⟨_, aState⟩ := aEntry
    obtain ⟨_, bState⟩ := bEntry
    subst enterA
    subst enterB
    obtain ⟨pre, post, pn, qn, pA, pB, qA, qB⟩ := ARM64.caller_trace base delta a b ea.1 eb.1 same a' b'
      (contract.result _ _ _ ra xa) (contract.result _ _ _ rb xb)
    exact ⟨((aPrefix.deterministic pA (pnA.trans pn.symm)).1).trans
        (bPrefix.deterministic pB (pnB.trans pn.symm)).1.symm,
      contract.trace_eq _ _ _ _ _ _ ra rb sameCall xa xb,
      ((aSuffix.deterministic qA (qnA.trans qn.symm)).1).trans
        (bSuffix.deterministic qB (qnB.trans qn.symm)).1.symm⟩

private theorem x86_end_to_end : X86EndToEnd := by
  intro os slide exec contract a b ea eb same lengths
  obtain ⟨ra, ka⟩ := x86_ready_and_public os slide a ea
  obtain ⟨rb, kb⟩ := x86_ready_and_public os slide b eb
  have sameCall : x86Call (X86_64.entered (x86Profile os) a) =
      x86Call (X86_64.entered (x86Profile os) b) := by
    rw [ka, kb, lengths, same.2.1, same.2.2.1]
  constructor
  · obtain ⟨ta, a', xa⟩ := contract.finishes _ ra
    obtain ⟨tb, b', xb⟩ := contract.finishes _ rb
    have crypto := contract.trace_eq _ _ _ _ _ _ ra rb sameCall xa xb
    subst tb
    obtain ⟨pre, post, outA, outB, pA, pB, pn, qA, qB, qn⟩ := X86_64.caller_trace _ _ a b ea.1 eb.1
      same _ _ (X86_64.replay_to_callee ea.1) (X86_64.replay_to_callee eb.1) a' b'
      (contract.result _ _ _ ra xa) (contract.result _ _ _ rb xb)
    exact ⟨pre, ta, post, ⟨_, a', outA, pA, pn, ra, xa, qA, qn⟩, ⟨_, b', outB, pB, pn, rb, xb, qB, qn⟩⟩

  · intro preA cryptoA postA preB cryptoB postB runA runB
    obtain ⟨enterA, a', outA, aPrefix, pnA, readyA, xa, aSuffix, qnA⟩ := runA
    obtain ⟨enterB, b', outB, bPrefix, pnB, readyB, xb, bSuffix, qnB⟩ := runB
    have ap := aPrefix.replay
    have bp := bPrefix.replay
    rw [pnA] at ap
    rw [pnB] at bp
    have aState := X86_64.Replay.deterministic ap (X86_64.replay_to_callee ea.1)
    have bState := X86_64.Replay.deterministic bp (X86_64.replay_to_callee eb.1)
    subst enterA
    subst enterB
    obtain ⟨pre, post, resultA, resultB, pA, pB, pn, qA, qB, qn⟩ := X86_64.caller_trace _ _ a b ea.1 eb.1
      same _ _ ap bp a' b' (contract.result _ _ _ ra xa) (contract.result _ _ _ rb xb)
    exact ⟨((aPrefix.deterministic pA (pnA.trans pn.symm)).1).trans
        (bPrefix.deterministic pB (pnB.trans pn.symm)).1.symm,
      contract.trace_eq _ _ _ _ _ _ ra rb sameCall xa xb,
      ((aSuffix.deterministic qA (qnA.trans qn.symm)).1).trans
        (bSuffix.deterministic qB (qnB.trans qn.symm)).1.symm⟩

private theorem riscv_end_to_end : RISCVEndToEnd := by
  intro p slide exec contract a b ea eb same lengths
  obtain ⟨ra, ka⟩ := riscv_ready_and_public p slide a ea
  obtain ⟨rb, kb⟩ := riscv_ready_and_public p slide b eb
  have frame : RISCV64.frameBase a = RISCV64.frameBase b := congrArg (fun sp => sp - 112) same.2.1
  have sameCall : riscvCall p (RISCV64.entered (profile := .linux) p a (slide + riscvEntry)) =
      riscvCall p (RISCV64.entered (profile := .linux) p b (slide + riscvEntry)) := by
    rw [ka, kb, lengths, frame, same.2.2.1]
  constructor
  · obtain ⟨ta, a', xa⟩ := contract.finishes _ ra
    obtain ⟨tb, b', xb⟩ := contract.finishes _ rb
    have crypto := contract.trace_eq _ _ _ _ _ _ ra rb sameCall xa xb
    subst tb
    obtain ⟨pre, post, outA, outB, pA, pB, pn, qA, qB, qn⟩ := RISCV64.caller_trace p _ _ a b ea.1 eb.1
      same _ _ (RISCV64.replay_to_callee ea.1) (RISCV64.replay_to_callee eb.1) a' b'
      (contract.result _ _ _ ra xa) (contract.result _ _ _ rb xb)
    exact ⟨pre, ta, post, ⟨_, a', outA, pA, pn, ra, xa, qA, qn⟩, ⟨_, b', outB, pB, pn, rb, xb, qB, qn⟩⟩

  · intro preA cryptoA postA preB cryptoB postB runA runB
    obtain ⟨enterA, a', outA, aPrefix, pnA, readyA, xa, aSuffix, qnA⟩ := runA
    obtain ⟨enterB, b', outB, bPrefix, pnB, readyB, xb, bSuffix, qnB⟩ := runB
    have ap := aPrefix.replay
    have bp := bPrefix.replay
    rw [pnA] at ap
    rw [pnB] at bp
    have aState := RISCV64.Replay.deterministic ap (RISCV64.replay_to_callee ea.1)
    have bState := RISCV64.Replay.deterministic bp (RISCV64.replay_to_callee eb.1)
    subst enterA
    subst enterB
    obtain ⟨pre, post, resultA, resultB, pA, pB, pn, qA, qB, qn⟩ := RISCV64.caller_trace p _ _ a b ea.1 eb.1
      same _ _ ap bp a' b' (contract.result _ _ _ ra xa) (contract.result _ _ _ rb xb)
    exact ⟨((aPrefix.deterministic pA (pnA.trans pn.symm)).1).trans
        (bPrefix.deterministic pB (pnB.trans pn.symm)).1.symm,
      contract.trace_eq _ _ _ _ _ _ ra rb sameCall xa xb,
      ((aSuffix.deterministic qA (qnA.trans qn.symm)).1).trans
        (bSuffix.deterministic qB (qnB.trans qn.symm)).1.symm⟩

theorem end_to_end_trace : EndToEndTraceExpected :=
  ⟨arm64_end_to_end, x86_end_to_end, riscv_end_to_end⟩

#print axioms end_to_end_trace

end Quic.TlsHash.LinkedProfiles
