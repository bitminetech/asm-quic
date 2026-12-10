import Proofs.QuicPut16ARM64
import Requirements.QuicPut16ARM64Trace

namespace Quic.Put16.ARM64
open Arm64

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
/-- The observation projection contains only public addresses and a fixed
sequence of accesses, independent of input and prior output bytes. -/
theorem observations_exact (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    observations base s =
      [.fetch base, .read (s.readReg64 .x0) 4,
       .fetch (base + 4),
       .fetch (base + 8), .write (s.readReg64 .x1) 1,
       .fetch (base + 12), .read (s.readReg64 .x0) 1,
       .fetch (base + 16), .write (s.readReg64 .x1 + 1) 1,
       .fetch (base + 20), .fetch (base + 24), .returnTo (s.readReg64 .lr)] := by
  simp only [observations, prefix_six, prefix_five base s entry, prefix_four base s entry,
    prefix_three base s entry, prefix_two, prefix_one base s entry]
  simp [prefixState, State.readReg64, State.writeReg32, State.writeReg64,
    State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write,
    entry.entryPC, BitVec.add_assoc]

/-- No architectural observation depends on the secret input contents. -/
theorem observations_public (base₁ base₂ : BitVec 64) (s₁ s₂ : State)
    (entry₁ : ScopedEntry base₁ s₁) (entry₂ : ScopedEntry base₂ s₂)
    (samePublic : PublicEquivalent base₁ s₁ base₂ s₂) :
    observations base₁ s₁ = observations base₂ s₂ := by
  rw [observations_exact base₁ s₁ entry₁, observations_exact base₂ s₂ entry₂]
  rcases samePublic with ⟨rfl, h0, h1, hlr⟩
  rw [h0, h1, hlr]

/-- The individual accesses are permitted at the states where they occur. -/
theorem access_grants (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    (prefixState base s 0).mem.canRead ((prefixState base s 0).readReg64 .x0) 4 = true ∧
    (prefixState base s 2).mem.canWrite ((prefixState base s 2).readReg64 .x1) 1 = true ∧
    (prefixState base s 3).mem.canRead ((prefixState base s 3).readReg64 .x0) 1 = true ∧
    (prefixState base s 4).mem.canWrite ((prefixState base s 4).readReg64 .x1 + 1) 1 = true := by
  exact ⟨(entry_grants base s entry).1, prefix_two_writable base s entry,
    prefix_three_readable base s entry, prefix_four_writable base s entry⟩

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
/-- The modeled external-effect trace is unchanged. -/
theorem no_effect_trace (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    (execute base s).trace = s.trace := by
  rw [← prefix_complete]
  change ((program base).evalInst (.ret .lr) (prefixState base s 6)).trace = s.trace
  rw [eval_return]
  simp only [prefix_six, prefix_five base s entry, prefix_four base s entry,
    prefix_three base s entry, prefix_two, prefix_one base s entry]
  rfl

set_option maxHeartbeats 800000 in
/-- Every listed observation is derived from the decoded instruction's
actual width and effective-address expression in the pinned evaluator. -/
theorem instruction_projection (base : BitVec 64) (s : State) :
    (instructionObservations base s).flatMap (fun x => x.getD []) = observations base s := by
  simp [instructionObservations, observations, instructions, observeInstruction,
    evalAddrMode, MemWidth.bytes, List.range_succ]

set_option maxHeartbeats 800000 in
/-- No instruction in the executed list is outside the projection's scope. -/
theorem instruction_projection_complete (base : BitVec 64) (s : State) :
    (instructionObservations base s).map Option.isSome = List.replicate 7 true := by
  simp [instructionObservations, instructions, observeInstruction, List.range_succ]

/-- Prior output contents and all other unrelated bytes do not affect the
result when the input value is the same. -/
theorem output_depends_only_on_input (base₁ base₂ : BitVec 64) (s₁ s₂ : State)
    (entry₁ : ScopedEntry base₁ s₁) (entry₂ : ScopedEntry base₂ s₂)
    (sameInput : s₁.mem.read64 (s₁.readReg64 .x0) = s₂.mem.read64 (s₂.readReg64 .x0)) :
    resultBytes (execute base₁ s₁) (s₁.readReg64 .x1) =
      resultBytes (execute base₂ s₂) (s₂.readReg64 .x1) := by
  rw [entry_reference base₁ s₁ entry₁, entry_reference base₂ s₂ entry₂, sameInput]

end Quic.Put16.ARM64
