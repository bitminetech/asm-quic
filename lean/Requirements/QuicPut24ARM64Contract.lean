import Requirements.QuicPut24ARM64Trace

namespace Quic.Put24.ARM64
open Arm64

/-- Typed model-level guarantees. Loader binding, mapped permissions, physical
    timing and observational correspondence require separate profile evidence. -/
structure MachineContract : Prop where
  execution : ∀ base s, ScopedEntry base s → ∃ final,
    Steps (program base) 8 s final ∧ final = expectedState s
  reference : ∀ base s, ScopedEntry base s →
    resultBytes (execute base s) (s.readReg64 .x1) =
      encode (UInt64.ofNat (s.mem.read64 (s.readReg64 .x0)).toNat)
  memoryFrame : ∀ base s, ScopedEntry base s → ∀ a,
    a ≠ s.readReg64 .x1 → a ≠ s.readReg64 .x1 + 1 → a ≠ s.readReg64 .x1 + 2 →
      (execute base s).mem.read8 a = s.mem.read8 a
  accessGrants : ∀ base s, ScopedEntry base s →
    (prefixState base s 0).mem.canRead ((prefixState base s 0).readReg64 .x0) 4 = true ∧
    (prefixState base s 2).mem.canWrite ((prefixState base s 2).readReg64 .x1) 1 = true ∧
    (prefixState base s 4).mem.canWrite ((prefixState base s 4).readReg64 .x1 + 1) 1 = true ∧
    (prefixState base s 5).mem.canWrite ((prefixState base s 5).readReg64 .x1 + 2) 1 = true
  tracePublic : ∀ base₁ base₂ s₁ s₂, ScopedEntry base₁ s₁ → ScopedEntry base₂ s₂ →
    PublicEquivalent base₁ s₁ base₂ s₂ → observations base₁ s₁ = observations base₂ s₂
  independentOutput : ∀ base₁ base₂ s₁ s₂, ScopedEntry base₁ s₁ → ScopedEntry base₂ s₂ →
    s₁.mem.read64 (s₁.readReg64 .x0) = s₂.mem.read64 (s₂.readReg64 .x0) →
    resultBytes (execute base₁ s₁) (s₁.readReg64 .x1) =
      resultBytes (execute base₂ s₂) (s₂.readReg64 .x1)
  projection : ∀ base s,
    (instructionObservations base s).flatMap (fun x => x.getD []) = observations base s ∧
    (instructionObservations base s).map Option.isSome = List.replicate 8 true
  externalTrace : ∀ base s, ScopedEntry base s → (execute base s).trace = s.trace

end Quic.Put24.ARM64
