import Expected.QuicVgetContract
import Requirements.QuicVgetARM64

namespace Quic.Vget.ARM64

open Quic.Put24.Contract Registered
open Arm64

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  core : Entry load.actualEntry s
  linked : LinkedCall os.profile load (s.mem.read8) (output s)
  returnAddress : s.readReg64 (.gpr 30) = returnPC load

def Executions (os : OS) (P : Load os.profile → State → State → Prop) : Prop :=
  ∀ load s t, LoadedEntry os load s → Fetched (program load.actualEntry) s (expectedTrace load.actualEntry s) t → NormalReturn s t →
    t.mem = referenceMemory s → P load s t

def PublicDuration : Prop := ∀ b₁ b₂ s₁ s₂, Entry b₁ s₁ → Entry b₂ s₂ →
  b₁ = b₂ → input s₁ = input s₂ → availablePtr s₁ = availablePtr s₂ →
  output s₁ = output s₂ → s₁.readReg64 (.gpr 30) = s₂.readReg64 (.gpr 30) →
  available s₁ = available s₂ → selectedWidth s₁ = selectedWidth s₂ →
  ∀ retireCost eventCost, duration retireCost eventCost (expectedTrace b₁ s₁) =
    duration retireCost eventCost (expectedTrace b₂ s₂)

def requirementsFor (os : OS) : Baseline.Requirements :=
  { equalRequirements with
    sufficientCapacity := Executions os fun _ s t => t.readReg64 (.gpr 0) = (if Enough (available s) (selectedWidth s) then 0 else 2)
    rollback := Executions os fun _ s t =>
      ¬ Enough (available s) (selectedWidth s) → t.mem = s.mem
    commitPropagation := Executions os fun _ s t =>
      ¬ Enough (available s) (selectedWidth s) → t.mem = s.mem
    timingModel := PublicDuration
    otherTimingClaims := PublicDuration
    callingConvention := LoadPreserved os.profile ∧ Contract ∧
      Executions os fun load _ t => t.pc = returnPC load }

def LinuxExpected : Prop := Baseline.Equal (requirementsFor .linux)
def WindowsExpected : Prop := Baseline.Equal (requirementsFor .windows)
def MacosExpected : Prop := Baseline.Equal (requirementsFor .macos)

end Quic.Vget.ARM64
