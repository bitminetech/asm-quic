import Expected.QuicCCAckedContract
import Requirements.QuicCCAckedARM64

namespace Quic.CCAcked.ARM64

open Quic.Put24.Contract Registered
open Arm64

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  core : Entry load.actualEntry s
  linked : LinkedCall os.profile load (s.mem.read8) (cc s)
  returnAddress : s.readReg64 (.gpr 30) = returnPC load

def Executions (os : OS) (P : Load os.profile → State → State → Prop) : Prop :=
  ∀ load s t, LoadedEntry os load s →
    Fetched (program load.actualEntry) s (expectedTrace load.actualEntry s) t → NormalReturn s t →
    t.mem = referenceMemory s → P load s t

def PublicAgreement (b₁ b₂ : Word) (s₁ s₂ : State) : Prop :=
  b₁ = b₂ ∧ cc s₁ = cc s₂ ∧ sentPtr s₁ = sentPtr s₂ ∧ sizePtr s₁ = sizePtr s₂ ∧
  before s₁ = before s₂ ∧ sent s₁ = sent s₂ ∧ ackedSize s₁ = ackedSize s₂

def PublicTrace : Prop := ∀ b₁ b₂ s₁ s₂, PublicAgreement b₁ b₂ s₁ s₂ →
  expectedTrace b₁ s₁ = expectedTrace b₂ s₂

def PublicDuration : Prop := ∀ b₁ b₂ s₁ s₂, PublicAgreement b₁ b₂ s₁ s₂ →
  ∀ retireCost eventCost, duration retireCost eventCost (expectedTrace b₁ s₁) =
    duration retireCost eventCost (expectedTrace b₂ s₂)

def LoadedContract (os : OS) : Prop := ∀ load (s : State), LoadedEntry os load s →
  ∃ t, Fetched (program load.actualEntry) s (expectedTrace load.actualEntry s) t ∧
    t.mem = referenceMemory s ∧ NormalReturn s t ∧ t.pc = returnPC load ∧
    (expectedTrace load.actualEntry s).length ≤ 640

def requirementsFor (os : OS) : Baseline.Requirements :=
  { equalRequirements with
    sufficientCapacity := Executions os fun _ s t => cc t = (transition (before s) (sent s) (ackedSize s)).status
    rollback := Executions os fun _ s t => updatesWindow (before s) (sent s) (ackedSize s) = false → t.mem = s.mem
    commitPropagation := Executions os fun _ s t => cc t = (transition (before s) (sent s) (ackedSize s)).status
    publicControlAndAddresses := PublicTrace
    timingModel := PublicDuration
    otherTimingClaims := PublicDuration
    callingConvention := LoadPreserved os.profile ∧ LoadedContract os ∧
      Executions os fun load _ t => t.pc = returnPC load }

def LinuxExpected : Prop := Baseline.Equal (requirementsFor .linux)
def WindowsExpected : Prop := Baseline.Equal (requirementsFor .windows)
def MacosExpected : Prop := Baseline.Equal (requirementsFor .macos)

end Quic.CCAcked.ARM64
