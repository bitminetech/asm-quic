import Expected.QuicCCLostContract
import Requirements.QuicCCLostX86_64

namespace Quic.CCLost.X86_64

open Quic.Put24.Contract Registered
open X86

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure LoadedEntry (os : OS) (load : Load os.profile) (s : Cpu) : Prop where
  core : Entry load.actualEntry s
  linked : LinkedCall os.profile load (s.mem.read) (conn s)
  returnAddress : s.mem.readSize .q s.regs.rsp = returnPC load

def Executions (os : OS) (P : Load os.profile → Cpu → Cpu → Prop) : Prop :=
  ∀ load s t, LoadedEntry os load s →
    Fetched load.actualEntry s (expectedTrace load.actualEntry s) t → NormalReturn s t →
    t.mem = referenceMemory s → P load s t

def PublicAgreement (b₁ b₂ : Word) (s₁ s₂ : Cpu) : Prop :=
  b₁ = b₂ ∧ conn s₁ = conn s₂ ∧ sentPtr s₁ = sentPtr s₂ ∧ nowPtr s₁ = nowPtr s₂ ∧
  s₁.regs.rsp = s₂.regs.rsp ∧ PublicDecisions (before s₁) (before s₂) (sent s₁) (sent s₂)

def PublicTrace : Prop := ∀ b₁ b₂ s₁ s₂, PublicAgreement b₁ b₂ s₁ s₂ →
  expectedTrace b₁ s₁ = expectedTrace b₂ s₂

def PublicDuration : Prop := ∀ b₁ b₂ s₁ s₂, PublicAgreement b₁ b₂ s₁ s₂ →
  ∀ retireCost eventCost, duration retireCost eventCost (expectedTrace b₁ s₁) =
    duration retireCost eventCost (expectedTrace b₂ s₂)

def requirementsFor (os : OS) : Baseline.Requirements :=
  { equalRequirements with
    sufficientCapacity := Executions os fun _ _ t => t.regs.rax = status
    rollback := Executions os fun _ s t => ¬ newEpoch (before s) (sent s) → t.mem = s.mem
    commitPropagation := Executions os fun _ _ t => t.regs.rax = status
    publicControlAndAddresses := PublicTrace
    timingModel := PublicDuration
    otherTimingClaims := PublicDuration
    callingConvention := LoadPreserved os.profile ∧ Contract ∧
      Executions os fun load _ t => t.rip = returnPC load }

def LinuxExpected : Prop := Baseline.Equal (requirementsFor .linux)
def WindowsExpected : Prop := Baseline.Equal (requirementsFor .windows)
def MacosExpected : Prop := Baseline.Equal (requirementsFor .macos)

end Quic.CCLost.X86_64
