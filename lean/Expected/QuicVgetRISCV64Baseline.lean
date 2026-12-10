import Expected.QuicVgetContract
import Requirements.QuicVgetRISCV64

namespace Quic.Vget.RISCV64

open Quic.Put24.Contract Registered
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

inductive OS where | linux

def OS.profile : OS → Profile
  | .linux => .linuxRV

structure LoadedEntry (os : OS) (load : Load os.profile) (c : Context) : Prop where
  core : Entry c
  base : c.base = load.actualEntry
  fetchAlignment : c.base.toNat % 4 = 0
  paddedCode : (Baseline.Region.mk c.base (imageBytes.length + 2)).Valid
  paddedFrame : Apart c.output 16 c.base (imageBytes.length + 2)
  upper : c.upper = 0x0013
  linked : LinkedCall os.profile load (readByte c) c.output
  returnAddress : c.target = returnPC load

def Executions (os : OS) (P : Load os.profile → Context → RAMMachine → Prop) : Prop :=
  ∀ load c t, LoadedEntry os load c → Fetched c.base c.initial (expectedTrace c) t → NormalReturn c t →
    t.mem = referenceMemory c → P load c t

def PublicDuration : Prop := ∀ a b : Context, Entry a → Entry b →
  a.base = b.base → a.input = b.input → a.capacity = b.capacity → a.output = b.output →
  a.target = b.target → available a = available b → selectedWidth a = selectedWidth b →
  ∀ retireCost eventCost, duration retireCost eventCost (expectedTrace a) =
    duration retireCost eventCost (expectedTrace b)

def requirementsFor (os : OS) : Baseline.Requirements :=
  { equalRequirements with
    sufficientCapacity := Executions os fun _ c t => t.regs.get? .x10 = some (if Enough (available c) (selectedWidth c) then 0 else 2)
    rollback := Executions os fun _ c t =>
      ¬ Enough (available c) (selectedWidth c) → t.mem = c.initial.mem
    commitPropagation := Executions os fun _ c t =>
      ¬ Enough (available c) (selectedWidth c) → t.mem = c.initial.mem
    timingModel := PublicDuration
    otherTimingClaims := PublicDuration
    callingConvention := LoadPreserved os.profile ∧ Contract ∧
      Executions os fun load _ t => t.regs.get? .PC = some (returnPC load) }

def LinuxExpected : Prop := Baseline.Equal (requirementsFor .linux)

end Quic.Vget.RISCV64
