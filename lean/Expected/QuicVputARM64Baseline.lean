import Expected.QuicVputContract
import Requirements.QuicVputARM64

namespace Quic.Vput.ARM64

open Quic.Put24.Contract Registered Arm64

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  core : Entry load.actualEntry s
  linked : LinkedCall os.profile load s.mem.read8
  stackAligned : s.sp.toNat % 16 = 0
  executableCall : s.mem.canExec load.actualCall (callExtent os.profile) = true
  returnAddress : s.readReg64 .lr = load.actualCall + 4
  callExtentValid : (Baseline.Region.mk load.actualCall (callExtent os.profile)).Valid
  callFrame : (Baseline.Region.mk (output s) 16).Disjoint
    ⟨load.actualCall, callExtent os.profile⟩

def Executions (os : OS) (P : Load os.profile → State → State → List Observation → Prop) : Prop :=
  ∀ load s t trace, LoadedEntry os load s → final load.actualEntry s = some (t, trace) → P load s t trace

def ObservationsAllowed (base : BitVec 64) (s : State) (events : List Observation) : Prop :=
  ∀ event ∈ events, match event with
    | .fetch a => FetchAllowed ((List.range words.length).map (· * 4)) base a
    | .read a n => ReadAllowed (s.readReg64 .x0) (s.readReg64 .x1) none a n
    | .write a n => Enough (value s) (available s) ∧ WriteAllowed (output s) a (widthClass (value s)) n
    | .returnTo a => a = s.readReg64 .lr

def Bound : Prop := ∀ s : State, fuel s ≤ 62

def PublicDuration : Prop :=
  ∀ b d s u, Entry b s → Entry d u → PublicEquivalent b d s u →
    ∀ (Environment : Type) (env : Environment) retireCost eventCost,
      ((final b s).map Prod.snd).map (duration env retireCost eventCost (fuel s)) =
      ((final d u).map Prod.snd).map (duration env retireCost eventCost (fuel u))

def requirementsFor (os : OS) : Baseline.Requirements :=
  { equalRequirements with
    image := imageBytes
    referenceStatus := Executions os fun _ s t _ => t.readReg64 .x0 = Registered.status (value s) (available s)
    sufficientCapacity := Executions os fun _ s t _ =>
      (t.readReg64 .x0 = 0) ↔ Enough (value s) (available s)
    rollback := Executions os fun _ s t _ => ¬ Enough (value s) (available s) → t.mem = s.mem
    commitPropagation := Executions os fun _ s t _ => ¬ Enough (value s) (available s) → t.mem = s.mem
    memoryBounds := FrameGuarantee ∧ Executions os fun load s _ trace => ObservationsAllowed load.actualEntry s trace
    callingConvention := LoadPreserved os.profile ∧ CallGuarantee ∧
      Executions os fun load _ t _ => t.pc = load.actualCall + 4
    terminationAndBounds := TerminationGuarantee ∧ Bound
    timingModel := PublicDuration
    otherTimingClaims := PublicDuration }

def LinuxExpected : Prop := Baseline.Equal (requirementsFor .linux)
def WindowsExpected : Prop := Baseline.Equal (requirementsFor .windows)
def MacosExpected : Prop := Baseline.Equal (requirementsFor .macos)

end Quic.Vput.ARM64
