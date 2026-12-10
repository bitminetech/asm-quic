import Expected.QuicVputContract
import Requirements.QuicVputX86_64

namespace Quic.Vput.X86_64

open Quic.Put24.Contract Registered X86

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure LoadedEntry (os : OS) (load : Load os.profile) (s : Cpu) : Prop where
  core : Entry load.actualEntry s
  linked : LinkedCall os.profile load s.mem.read
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnAddress : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  callExtentValid : (Baseline.Region.mk load.actualCall (callExtent os.profile)).Valid
  callFrame : (Baseline.Region.mk (s.regs.rdx) 16).Disjoint
    ⟨load.actualCall, callExtent os.profile⟩

def Executions (os : OS) (P : Load os.profile → Cpu → Cpu → List Observation → Prop) : Prop :=
  ∀ load s t trace, LoadedEntry os load s → final load.actualEntry s = some (t, trace) → P load s t trace

def ObservationsAllowed (base : BitVec 64) (s : Cpu) (events : List Observation) : Prop :=
  ∀ event ∈ events, match event with
    | .fetch a => FetchAllowed (sites) base a
    | .read a n => ReadAllowed (s.regs.rdi) (s.regs.rsi) (some s.regs.rsp) a n
    | .write a n => Enough (value s) (available s) ∧ WriteAllowed (s.regs.rdx) a (widthClass (value s)) n
    | .returnTo a => a = s.mem.readSize .q s.regs.rsp

def Bound : Prop := ∀ s : Cpu, fuel s ≤ 59

def PublicDuration : Prop :=
  ∀ b d s u, Entry b s → Entry d u → PublicEquivalent b d s u →
    ∀ (Environment : Type) (env : Environment) retireCost eventCost,
      ((final b s).map Prod.snd).map (duration env retireCost eventCost (fuel s)) =
      ((final d u).map Prod.snd).map (duration env retireCost eventCost (fuel u))

def requirementsFor (os : OS) : Baseline.Requirements :=
  { equalRequirements with
    image := bytes
    referenceStatus := Executions os fun _ s t _ => t.regs.rax = Registered.status (value s) (available s)
    sufficientCapacity := Executions os fun _ s t _ =>
      (t.regs.rax = 0) ↔ Enough (value s) (available s)
    rollback := Executions os fun _ s t _ => ¬ Enough (value s) (available s) → t.mem = s.mem
    commitPropagation := Executions os fun _ s t _ => ¬ Enough (value s) (available s) → t.mem = s.mem
    memoryBounds := FrameGuarantee ∧ Executions os fun load s _ trace => ObservationsAllowed load.actualEntry s trace
    callingConvention := LoadPreserved os.profile ∧ CallGuarantee ∧
      Executions os fun load _ t _ => t.rip = load.actualCall + 5
    terminationAndBounds := TerminationGuarantee ∧ Bound
    timingModel := PublicDuration
    otherTimingClaims := PublicDuration }

def LinuxExpected : Prop := Baseline.Equal (requirementsFor .linux)
def WindowsExpected : Prop := Baseline.Equal (requirementsFor .windows)
def MacosExpected : Prop := Baseline.Equal (requirementsFor .macos)

end Quic.Vput.X86_64
