import Expected.QuicVgetContract
import Requirements.QuicVgetX86_64

namespace Quic.Vget.X86_64

open Quic.Put24.Contract Registered
open X86

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure LoadedEntry (os : OS) (load : Load os.profile) (s : Cpu) : Prop where
  core : Entry load.actualEntry s
  linked : LinkedCall os.profile load (s.mem.read) (output s)
  returnAddress : s.mem.readSize .q s.regs.rsp = returnPC load

def Executions (os : OS) (P : Load os.profile → Cpu → Cpu → Prop) : Prop :=
  ∀ load s t, LoadedEntry os load s → Fetched load.actualEntry s (expectedTrace load.actualEntry s) t → NormalReturn s t →
    t.mem = referenceMemory s → P load s t

def PublicDuration : Prop := ∀ b₁ b₂ s₁ s₂, Entry b₁ s₁ → Entry b₂ s₂ →
  b₁ = b₂ → input s₁ = input s₂ → availablePtr s₁ = availablePtr s₂ →
  output s₁ = output s₂ → s₁.regs.rsp = s₂.regs.rsp →
  s₁.mem.readSize .q s₁.regs.rsp = s₂.mem.readSize .q s₂.regs.rsp →
  available s₁ = available s₂ → selectedWidth s₁ = selectedWidth s₂ →
  ∀ retireCost eventCost, duration retireCost eventCost (expectedTrace b₁ s₁) =
    duration retireCost eventCost (expectedTrace b₂ s₂)

def requirementsFor (os : OS) : Baseline.Requirements :=
  { equalRequirements with
    sufficientCapacity := Executions os fun _ s t => t.regs.rax = (if Enough (available s) (selectedWidth s) then 0 else 2)
    rollback := Executions os fun _ s t =>
      ¬ Enough (available s) (selectedWidth s) → t.mem = s.mem
    commitPropagation := Executions os fun _ s t =>
      ¬ Enough (available s) (selectedWidth s) → t.mem = s.mem
    timingModel := PublicDuration
    otherTimingClaims := PublicDuration
    callingConvention := LoadPreserved os.profile ∧ Contract ∧
      Executions os fun load _ t => t.rip = returnPC load }

def LinuxExpected : Prop := Baseline.Equal (requirementsFor .linux)
def WindowsExpected : Prop := Baseline.Equal (requirementsFor .windows)
def MacosExpected : Prop := Baseline.Equal (requirementsFor .macos)

end Quic.Vget.X86_64
