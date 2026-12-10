import Proofs.QuicPut24ARM64
import Requirements.QuicPut24ARM64Trace

namespace Quic.Put24.ARM64
open Arm64

set_option maxHeartbeats 1200000 in
set_option linter.unusedSimpArgs false in
theorem observations_exact (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    observations base s =
      [.fetch base, .read (s.readReg64 .x0) 4,
       .fetch (base + 4), .fetch (base + 8), .write (s.readReg64 .x1) 1,
       .fetch (base + 12), .fetch (base + 16), .write (s.readReg64 .x1 + 1) 1,
       .fetch (base + 20), .write (s.readReg64 .x1 + 2) 1,
       .fetch (base + 24), .fetch (base + 28), .returnTo (s.readReg64 .lr)] := by
  obtain ⟨readable, w0, w1, w2⟩ := entry_grants base s entry
  simp only [observations, prefix_seven, prefix_six base s readable w0 w1 w2,
    prefix_five base s readable w0 w1, prefix_four, prefix_three base s readable w0,
    prefix_two, prefix_one base s readable]
  simp [prefixState, State.readReg64, State.readReg32, State.writeReg32, State.writeReg64,
    State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write,
    entry.entryPC, BitVec.add_assoc]

theorem observations_public (base₁ base₂ : BitVec 64) (s₁ s₂ : State)
    (entry₁ : ScopedEntry base₁ s₁) (entry₂ : ScopedEntry base₂ s₂)
    (samePublic : PublicEquivalent base₁ s₁ base₂ s₂) :
    observations base₁ s₁ = observations base₂ s₂ := by
  rw [observations_exact base₁ s₁ entry₁, observations_exact base₂ s₂ entry₂]
  rcases samePublic with ⟨rfl, h0, h1, hlr⟩
  rw [h0, h1, hlr]

theorem access_grants (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    (prefixState base s 0).mem.canRead ((prefixState base s 0).readReg64 .x0) 4 = true ∧
    (prefixState base s 2).mem.canWrite ((prefixState base s 2).readReg64 .x1) 1 = true ∧
    (prefixState base s 4).mem.canWrite ((prefixState base s 4).readReg64 .x1 + 1) 1 = true ∧
    (prefixState base s 5).mem.canWrite ((prefixState base s 5).readReg64 .x1 + 2) 1 = true := by
  obtain ⟨readable, w0, w1, w2⟩ := entry_grants base s entry
  refine ⟨readable, ?_, ?_, ?_⟩
  · rw [prefix_two, prefix_one base s readable]
    simpa [State.readReg64, State.writeReg32, State.writeReg64, State.advancePC, State.setPC,
      RegFile.read, RegFile.write] using w0
  · rw [prefix_four, prefix_three base s readable w0, prefix_two, prefix_one base s readable]
    simpa [State.readReg64, State.readReg32, State.writeReg32, State.writeReg64, State.advancePC,
      State.setPC, State.setMem, RegFile.read, RegFile.write] using w1
  · rw [prefix_five base s readable w0 w1, prefix_four, prefix_three base s readable w0,
      prefix_two, prefix_one base s readable]
    simpa [State.readReg64, State.readReg32, State.writeReg32, State.writeReg64, State.advancePC,
      State.setPC, State.setMem, RegFile.read, RegFile.write] using w2

theorem no_effect_trace (base : BitVec 64) (s : State) (entry : ScopedEntry base s) :
    (execute base s).trace = s.trace := by
  rw [expectedState_eq base s entry]
  rfl

set_option maxHeartbeats 1200000 in
theorem instruction_projection (base : BitVec 64) (s : State) :
    (instructionObservations base s).flatMap (fun x => x.getD []) = observations base s := by
  simp [instructionObservations, observations, instructions, observeInstruction,
    evalAddrMode, MemWidth.bytes, List.range_succ]

theorem instruction_projection_complete (base : BitVec 64) (s : State) :
    (instructionObservations base s).map Option.isSome = List.replicate 8 true := by
  simp [instructionObservations, instructions, observeInstruction, List.range_succ]

theorem output_depends_only_on_input (base₁ base₂ : BitVec 64) (s₁ s₂ : State)
    (entry₁ : ScopedEntry base₁ s₁) (entry₂ : ScopedEntry base₂ s₂)
    (sameInput : s₁.mem.read64 (s₁.readReg64 .x0) = s₂.mem.read64 (s₂.readReg64 .x0)) :
    resultBytes (execute base₁ s₁) (s₁.readReg64 .x1) =
      resultBytes (execute base₂ s₂) (s₂.readReg64 .x1) := by
  rw [entry_reference base₁ s₁ entry₁, entry_reference base₂ s₂ entry₂, sameInput]

end Quic.Put24.ARM64
