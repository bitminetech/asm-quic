import Expected.QuicVputContract
import Requirements.QuicVputRISCV64

noncomputable section

namespace Quic.Vput.RISCV64

open Quic.Put24.Contract Registered LeanRV64D Quic.RISCV64.LinuxRAM

structure LoadedEntry (load : Load .linuxRV) (s : EntryContext) : Prop where
  core : Entry s
  base : s.base = load.actualEntry
  terminalHalfword : s.upper = 0x0001
  alignedEntry : s.base.toNat % 4 = 0
  fetchExtent : (Baseline.Region.mk s.base 84).Valid
  paddingFrame : (Baseline.Region.mk s.base 84).Disjoint ⟨s.output, 16⟩
  linked : LinkedCall .linuxRV load (fun a => (mappedBytes s.mapping a 1).setWidth 8)
  executableCall : s.scope load.actualCall (callExtent .linuxRV) (.InstructionFetch ())
  returnAddress : s.target = load.actualCall + 4
  callExtentValid : (Baseline.Region.mk load.actualCall (callExtent .linuxRV)).Valid
  callFrame : (Baseline.Region.mk (s.output) 16).Disjoint
    ⟨load.actualCall, callExtent .linuxRV⟩

def Executions (P : Load .linuxRV → EntryContext → RAMMachine → List Observation → Prop) : Prop :=
  ∀ load s t trace, LoadedEntry load s → final s = .ok (some trace) t → P load s t trace

def ObservationsAllowed (base : BitVec 64) (s : EntryContext) (events : List Observation) : Prop :=
  ∀ event ∈ events, match event with
    | .fetch a => FetchAllowed (sites) base a
    | .read a n => ReadAllowed (s.input) (s.capacity) none a n
    | .write a n => Enough (value s) (available s) ∧ WriteAllowed (s.output) a (widthClass (value s)) n
    | .returnTo a => a = s.target

def Bound : Prop := ∀ s : EntryContext, fuel s ≤ 62

def PublicDuration : Prop :=
  ∀ s u, Entry s → Entry u → PublicEquivalent s u →
    ∀ (Environment : Type) (env : Environment) retireCost eventCost,
      (observations s).map (duration env retireCost eventCost (fuel s)) =
      (observations u).map (duration env retireCost eventCost (fuel u))

def requirementsFor : Baseline.Requirements :=
  { equalRequirements with
    image := imageBytes.map UInt8.ofBitVec
    referenceStatus := Executions fun _ s t _ => t.regs.get? .x10 = some (Registered.status (value s) (available s))
    sufficientCapacity := Executions fun _ s t _ =>
      (t.regs.get? .x10 = some 0) ↔ Enough (value s) (available s)
    rollback := Executions fun _ s t _ => ¬ Enough (value s) (available s) → t.mem = s.initial.mem
    commitPropagation := Executions fun _ s t _ => ¬ Enough (value s) (available s) → t.mem = s.initial.mem
    memoryBounds := FrameGuarantee ∧ Executions fun load s _ trace => ObservationsAllowed load.actualEntry s trace
    callingConvention := LoadPreserved .linuxRV ∧ CallGuarantee ∧
      Executions fun load _ t _ => t.regs.get? .PC = some (load.actualCall + 4)
    terminationAndBounds := TerminationGuarantee ∧ Bound
    timingModel := PublicDuration
    otherTimingClaims := PublicDuration }

def LinuxExpected : Prop := Baseline.Equal requirementsFor

end Quic.Vput.RISCV64
