import Requirements.QuicPut16ARM64Trace

namespace Quic.Put16.ARM64

open Arm64

/-- Machine-level contract for the ARM64 helper. Environment ownership,
loader binding, physical timing and the observational model correspondence
are separate trusted target-profile obligations. -/
structure MachineContract : Prop where
  execution : ∀ base s, ScopedEntry base s → ∃ final,
    Steps (program base) 7 s final ∧ final = expectedState s
  reference : ∀ base s, ScopedEntry base s →
    resultBytes (execute base s) (s.readReg64 .x1) =
      (Quic.Put16.reference (UInt64.ofNat (s.mem.read64 (s.readReg64 .x0)).toNat)).toList
  memoryFrame : ∀ base s, ScopedEntry base s → ∀ a,
    a ≠ s.readReg64 .x1 → a ≠ s.readReg64 .x1 + 1 →
      (execute base s).mem.read8 a = s.mem.read8 a
  accessGrants : ∀ base s, ScopedEntry base s →
    (prefixState base s 0).mem.canRead ((prefixState base s 0).readReg64 .x0) 4 = true ∧
    (prefixState base s 2).mem.canWrite ((prefixState base s 2).readReg64 .x1) 1 = true ∧
    (prefixState base s 3).mem.canRead ((prefixState base s 3).readReg64 .x0) 1 = true ∧
    (prefixState base s 4).mem.canWrite ((prefixState base s 4).readReg64 .x1 + 1) 1 = true
  tracePublic : ∀ base₁ base₂ s₁ s₂, ScopedEntry base₁ s₁ → ScopedEntry base₂ s₂ →
    PublicEquivalent base₁ s₁ base₂ s₂ → observations base₁ s₁ = observations base₂ s₂
  independentOutput : ∀ base₁ base₂ s₁ s₂, ScopedEntry base₁ s₁ → ScopedEntry base₂ s₂ →
    s₁.mem.read64 (s₁.readReg64 .x0) = s₂.mem.read64 (s₂.readReg64 .x0) →
    resultBytes (execute base₁ s₁) (s₁.readReg64 .x1) =
      resultBytes (execute base₂ s₂) (s₂.readReg64 .x1)
  projection : ∀ base s,
    (instructionObservations base s).flatMap (fun x => x.getD []) = observations base s ∧
    (instructionObservations base s).map Option.isSome = List.replicate 7 true
  externalTrace : ∀ base s, ScopedEntry base s → (execute base s).trace = s.trace

end Quic.Put16.ARM64
