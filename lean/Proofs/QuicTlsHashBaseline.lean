import Expected.QuicTlsHashBaseline
import Proofs.QuicTlsHashAccess

namespace Quic.TlsHash.LinkedProfiles

private theorem audit_crypto {State : Type} {exec : State → CryptoTrace → State → Prop}
    {ready : State → Prop} {returned : State → State → Prop} {key : State → PublicCall}
    {target : Address} {text stack above : Nat}
    (contract : CalleeTraceContract exec ready returned key target text stack above)
    {s t : State} {trace : CryptoTrace} (valid : ready s) (executed : exec s trace t) :
    CryptoAudit (key s) target text stack above trace := by
  refine ⟨contract.bounded _ _ _ valid executed, ?_⟩
  intro event membership
  obtain ⟨code, accesses⟩ := contract.memory _ _ _ valid executed event membership
  exact ⟨code, accesses, contract.inert _ _ _ valid executed event membership⟩

private theorem stp_trace (base : Address) (s : Arm64.State) (offset : Address) (a b : Arm64.Reg) :
    (ARM64.saveOther base s offset a b).trace = s.trace := by
  change (if !s.spAligned then _ else _ : Arm64.State).trace = _
  split
  · rfl
  · change (if !(s.mem.canWrite (s.sp + offset) 8 && s.mem.canWrite (s.sp + offset + 8) 8)
      then _ else _ : Arm64.State).trace = _
    split <;> rfl

private theorem ldp_trace (base : Address) (s : Arm64.State) (offset : Address) (a b : Arm64.Reg) :
    (ARM64.restoreOne base s offset a b).trace = s.trace := by
  change (if !s.spAligned then _ else _ : Arm64.State).trace = _
  split
  · rfl
  · change (if !(s.mem.canRead (s.sp + offset) 8 && s.mem.canRead (s.sp + offset + 8) 8)
      then _ else _ : Arm64.State).trace = _
    split <;> rfl

private theorem ldp_post_trace (base : Address) (s : Arm64.State) :
    ((ARM64.program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s).trace = s.trace := by
  change (if !s.spAligned then _ else _ : Arm64.State).trace = _
  split
  · rfl
  · change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _ : Arm64.State).trace = _
    split <;> rfl

private theorem arm64_effects (base delta : Address) (s t : Arm64.State)
    (entry : ARM64.EntryConditions base delta s)
    (returned : ARM64.ShaReturn (ARM64.expectedCall base delta (ARM64.savePrologue base s)) t) :
    (ARM64.restoreFull base t).trace = s.trace := by
  have effect := returned.2.2.2.2.2.2.2.2.2.1
  unfold ARM64.restoreFull ARM64.restoreFive
  rw [ARM64.return_instruction]
  change (((ARM64.program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) _).trace = _)
  rw [ldp_post_trace]
  repeat rw [ldp_trace]
  rw [effect]
  change (ARM64.relocatedCall base delta (ARM64.savePrologue base s)).trace = _
  rw [ARM64.relocated_shape]
  change (ARM64.savePrologue base s).trace = _
  unfold ARM64.savePrologue ARM64.saveTail
  repeat rw [stp_trace]
  change (((ARM64.program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s).trace = _)
  have left : s.mem.canWrite (s.sp - 96#64) 8 = true := by simpa using entry.grants 0 (by decide)
  have right : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true := by simpa using entry.grants 1 (by decide)
  rw [ARM64.save_first base s entry.aligned left right]
  rfl

private theorem arm64_all_runs : Arm64RunGuarantee := by
  intro os slide exec contract s entry resumed pre crypto post valid stack begin n ready executed suffix k
  let base := slide + arm64Entry os
  let delta := arm64Delta os
  have h := (begin.deterministic (ARM64.observed_entry base delta s valid.1) n).2
  subst entry
  have returned := contract.result _ _ _ ready executed
  have path : Arm64Trace os slide exec s pre crypto post :=
    ⟨_, resumed, begin, n, ready, executed, suffix, k⟩
  have accesses := arm64_caller_accesses os slide exec s pre crypto post valid stack path contract.result
  have audit := audit_crypto contract ready executed
  have proof := ARM64.outcome_from_post (fun _ t => t = resumed) base delta s valid.1
    ⟨resumed, rfl, returned⟩
  obtain ⟨out, _, _, pure, _, final⟩ := proof
  subst out
  have length := congrArg PublicCall.length (arm64_ready_and_public os slide s valid).2
  have bound := audit.1
  rw [length] at bound
  dsimp only at bound
  exact ⟨final, accesses, audit, arm64_effects base delta s resumed valid.1 returned, by omega⟩

private theorem x86_all_runs : X86RunGuarantee := by
  intro os slide exec contract s entry resumed out pre crypto post valid stack begin n ready executed suffix k
  let profile := x86Profile os
  let base := slide + x86Entry os
  have startReplay := begin.replay
  rw [n] at startReplay
  have input := X86_64.Replay.deterministic startReplay (X86_64.replay_to_callee valid.1)
  subst entry
  have path : X86Trace os slide exec s pre crypto post :=
    ⟨_, resumed, out, begin, n, ready, executed, suffix, k⟩
  have accesses := x86_caller_accesses os slide exec s pre crypto post valid stack path contract.result
  have audit := audit_crypto contract ready executed
  have proof := X86_64.outcome_from_post (fun _ t => t = resumed) valid.1
    ⟨resumed, rfl, contract.result _ _ _ ready executed⟩
  obtain ⟨c, t, result, _, equal, epilogue, final⟩ := proof
  subst t
  have exitPath := suffix.replay
  rw [k] at exitPath
  have same := X86_64.Replay.deterministic exitPath epilogue
  subst result
  have length := congrArg PublicCall.length (x86_ready_and_public os slide s valid).2
  have bound := audit.1
  rw [length] at bound
  dsimp only at bound
  exact ⟨final, accesses, audit, by omega⟩

private theorem riscv_all_runs : RISCVRunGuarantee := by
  intro p slide exec contract s entry resumed out pre crypto post valid stack begin n ready executed suffix k
  have startReplay := begin.replay
  rw [n] at startReplay
  have input := RISCV64.Replay.deterministic startReplay (RISCV64.replay_to_callee valid.1)
  subst entry
  have path : RISCVTrace p slide exec s pre crypto post :=
    ⟨_, resumed, out, begin, n, ready, executed, suffix, k⟩
  have accesses := riscv_caller_accesses p slide exec s pre crypto post valid stack path contract.result
  have audit := audit_crypto contract ready executed
  have proof := RISCV64.outcome_from_post (fun _ t => t = resumed) valid.1
    ⟨resumed, rfl, contract.result _ _ _ ready executed⟩
  obtain ⟨c, t, result, _, equal, epilogue, final⟩ := proof
  subst t
  have exitPath := suffix.replay
  rw [k] at exitPath
  have same := RISCV64.Replay.deterministic exitPath epilogue
  subst result
  have length := congrArg PublicCall.length (riscv_ready_and_public p slide s valid).2
  have bound := audit.1
  rw [length] at bound
  dsimp only at bound
  exact ⟨final, accesses, audit, by omega⟩

private theorem x86_decode_ordinary (code : List UInt8) (i : X86.Instr)
    (loaded : X86_64.decode code = some i) : X86OrdinaryOp i := by
  fun_cases X86_64.decode code <;> simp_all only [X86_64.decode, Option.some.injEq, reduceCtorEq] <;> subst i <;> exact True.intro

private theorem x86_no_system_instructions : X86NoSystemInstructions := by
  intro link base s i h
  exact x86_decode_ordinary _ _ h

private theorem reference_independence : ReferenceIndependence := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b outA outB ha hb transcripts
    refine ⟨ha.2.2.2.1.trans hb.2.2.2.1.symm, ?_⟩
    intro i hi
    have calcA := ha.2.2.2.2.2.2 i hi
    have calcB := hb.2.2.2.2.2.2 i hi
    change _ = (EthLib.Cryptography.Hash.Sha256.hash32 (arm64Transcript a)).toList[i]! at calcA
    change _ = (EthLib.Cryptography.Hash.Sha256.hash32 (arm64Transcript b)).toList[i]! at calcB
    rw [calcA, calcB, transcripts]
  · intro a b outA outB ha hb transcripts
    refine ⟨ha.2.2.2.1.trans hb.2.2.2.1.symm, ?_⟩
    have calcA := ha.2.2.2.2.2.1
    have calcB := hb.2.2.2.2.2.1
    change _ = (EthLib.Cryptography.Hash.Sha256.hash32 (x86Transcript a)).toList at calcA
    change _ = (EthLib.Cryptography.Hash.Sha256.hash32 (x86Transcript b)).toList at calcB
    rw [calcA, calcB, transcripts]
  · intro p a b outA outB ha hb transcripts
    refine ⟨ha.2.2.1.trans hb.2.2.1.symm, ?_⟩
    have calcA := ha.2.2.2.2.1
    have calcB := hb.2.2.2.2.1
    change _ = (EthLib.Cryptography.Hash.Sha256.hash32 (riscvTranscript p a)).toList at calcA
    change _ = (EthLib.Cryptography.Hash.Sha256.hash32 (riscvTranscript p b)).toList at calcB
    rw [calcA, calcB, transcripts]

private theorem timing_model : TimingExpected := by
  intro _ _ a b policy duration environment preA cryptoA postA preB cryptoB postB left right
  obtain ⟨hp, hc, hs⟩ := policy.2 _ _ _ _ _ _ left right
  rw [hp, hc, hs]

theorem baseline_equal : BaselineExpected :=
  ⟨linked, linked_callee_image, end_to_end_trace, arm64_all_runs, x86_all_runs, x86_no_system_instructions, riscv_all_runs, reference_independence, timing_model⟩

#print axioms baseline_equal

end Quic.TlsHash.LinkedProfiles
