import Expected.QuicTlsHashAccess
import Proofs.QuicTlsHashEndToEnd

namespace Quic.TlsHash.LinkedProfiles

private theorem add_fits (base : Address) (extent off width : Nat)
    (total : base.toNat + extent ≤ 2^64) (offset : off + width ≤ extent) (positive : 0 < width) :
    fits base extent (base + BitVec.ofNat 64 off) width := by
  have addr := X86_64.offset_nat base off (by omega)
  unfold fits
  rw [addr]
  omega

private theorem frame_lower (sp : Address) (n : Nat) (lower : n ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 n).toNat = sp.toNat - n := by
  have count : (BitVec.ofNat 64 n).toNat = n := by
    have limit := sp.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 n).toNat ≤ sp.toNat; rw [count]; exact lower), count]

theorem arm64_caller_accesses : Arm64CallerAccesses := by
  intro os slide exec s pre crypto post entry stack run result event membership
  let base := slide + arm64Entry os
  let delta := arm64Delta os
  obtain ⟨c, t, begin, n, ready, executed, tail, k⟩ := run
  have ⟨preEq, stateEq⟩ := begin.deterministic (ARM64.observed_entry base delta s entry.1) n
  subst c
  have suffix := ARM64.observed_return base delta s t entry.1 (result _ _ _ ready executed)
  have postEq := (tail.deterministic suffix k).1
  rw [preEq, postEq] at membership
  let frame := s.sp - 96
  have total : frame.toNat + 96 ≤ 2^64 := by
    have bound := stack.1
    change (s.sp - BitVec.ofNat 64 96).toNat + 96 ≤ 2^64
    rw [frame_lower s.sp 96 (by omega)]
    have limit := s.sp.isLt
    omega
  have word (i : Nat) (fit : i + 16 ≤ 96) :
      fits frame 96 (frame + BitVec.ofNat 64 i) 16 := add_fits frame 96 i 16 total fit (by decide)
  have zero : fits frame 96 frame 16 := by simpa using word 0 (by decide)
  simp only [List.mem_append, ARM64.saveTrace, ARM64.saveTailTrace, ARM64.callTrace,
    ARM64.restoreTrace, List.mem_cons, List.not_mem_nil, or_false] at membership
  rcases membership with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl))
  all_goals
    first | exact True.intro | exact zero | exact word 16 (by decide) | exact word 32 (by decide) |
      exact word 48 (by decide) | exact word 64 (by decide) | exact word 80 (by decide)

theorem x86_caller_accesses : X86CallerAccesses := by
  intro os slide exec s pre crypto post entry stack run result event membership
  obtain ⟨c, t, out, begin, n, ready, executed, tail, k⟩ := run
  have allowed := X86_64.caller_stack_accesses entry.1 begin n (result _ _ _ ready executed) tail k _ membership
  let sp := s.regs.rsp
  have lb : 600 ≤ sp.toNat := stack.1
  have base : (sp - 96).toNat = sp.toNat - 96 := frame_lower sp 96 (by exact Nat.le_trans (by decide) lb)
  have owned (i : Nat) (small : i < 6) : fits (sp-96) 96 (sp - BitVec.ofNat 64 (8 * (i+1))) 8 := by
    unfold fits
    rw [base, frame_lower sp (8*(i+1)) (by omega)]
    omega
  cases a : event.access with
  | none => exact True.intro
  | some word =>
    rw [a] at allowed
    cases word with
    | read address =>
      change address = sp ∨ ∃ i < 6, address = sp - BitVec.ofNat 64 (8*(i+1)) at allowed
      change fits (sp - 96) 104 address 8
      rcases allowed with rfl | ⟨i, fit, rfl⟩
      · unfold fits
        rw [base]
        omega
      · have h := owned i fit
        unfold fits at h ⊢
        omega
    | write address =>
      change address = sp - 96 ∨ ∃ i < 6, address = sp - BitVec.ofNat 64 (8*(i+1)) at allowed
      change fits (sp - 96) 96 address 8
      rcases allowed with rfl | ⟨i, fit, rfl⟩
      · unfold fits
        omega
      · exact owned i fit

private theorem riscv_save_access (base frame : Address) (n : Nat) (limit : n ≤ 13)
    (total : frame.toNat + 112 ≤ 2^64) :
    ∀ event ∈ RISCV64.stackSaveTrace base frame n, RISCVAccess frame event.access := by
  induction n with
  | zero =>
    intro event member
    change event ∈ [_] at member
    cases List.mem_singleton.mp member
    exact True.intro
  | succ n ih =>
    intro event member
    rcases List.mem_append.mp member with earlier | one
    · exact ih (by omega) event earlier
    · cases List.mem_singleton.mp one
      exact add_fits frame 112 _ 8 total (by omega) (by decide)

private theorem riscv_restore_access (base frame : Address) (n : Nat) (limit : n ≤ 13)
    (total : frame.toNat + 112 ≤ 2^64) :
    ∀ event ∈ RISCV64.stackRestoreTrace base frame n, RISCVAccess frame event.access := by
  induction n with
  | zero => simp [RISCV64.stackRestoreTrace]
  | succ n ih =>
    intro event member
    rcases List.mem_append.mp member with earlier | one
    · exact ih (by omega) event earlier
    · cases List.mem_singleton.mp one
      exact add_fits frame 112 _ 8 total (by omega) (by decide)

theorem riscv_caller_accesses : RISCVCallerAccesses := by
  intro p slide exec s pre crypto post entry stack run result event membership
  let base := slide + riscvEntry
  obtain ⟨c, t, out, begin, n, ready, executed, tail, k⟩ := run
  have ⟨preEq, stateEq⟩ := begin.deterministic (RISCV64.observed_to_callee entry.1) n
  subst c
  obtain ⟨_, suffix, _⟩ := RISCV64.observed_from_callee entry.1 (result _ _ _ ready executed)
  have postEq := (tail.deterministic suffix k).1
  rw [preEq, postEq] at membership
  let frame := RISCV64.frameBase s
  have total : frame.toNat + 112 ≤ 2^64 := by
    have bound := stack.1
    change (RISCV64.stackPointer s - BitVec.ofNat 64 112).toNat + 112 ≤ 2^64
    rw [frame_lower _ 112 (by omega)]
    have limit := (RISCV64.stackPointer s).isLt
    omega
  simp only [List.mem_append] at membership
  rcases membership with (save | calls) | (restore | returns)
  · exact riscv_save_access base frame 13 (by decide) total event save
  · simp only [RISCV64.callTrace, List.mem_cons, List.not_mem_nil, or_false] at calls
    rcases calls with rfl | rfl | rfl <;> exact True.intro
  · exact riscv_restore_access base frame 13 (by decide) total event restore
  · simp only [RISCV64.returnTrace, List.mem_cons, List.not_mem_nil, or_false] at returns
    rcases returns with rfl | rfl <;> exact True.intro

theorem caller_accesses : CallerAccessExpected :=
  ⟨arm64_caller_accesses, x86_caller_accesses, riscv_caller_accesses⟩

#print axioms caller_accesses

end Quic.TlsHash.LinkedProfiles
