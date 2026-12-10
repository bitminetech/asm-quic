import Expected.QuicGet24Contract
import Requirements.QuicGet24ARM64Equal

namespace Quic.Get24.ARM64

open Arm64 Contract

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  machine : EqualEntry load.actualEntry s
  link : s.readReg64 (.gpr 30) = load.actualCall + 4
  returnAligned : (load.actualCall + 4).toNat % 4 = 0
  continuationExtent : (Baseline.Region.mk load.actualCall 8).Valid

def publicKey (os : OS) (load : Load os.profile) (s : State) : Public :=
  ⟨load.actualEntry, s.readReg64 (.gpr 0), s.readReg64 (.gpr 1),
    s.sp, s.readReg64 (.gpr 30)⟩

def All (os : OS) (P : (load : Load os.profile) → State → Prop) : Prop :=
  ∀ load s, LoadedEntry os load s → P load s

def IsRunning (out : State) : Prop := out.readReg64 (.gpr 0) = 0 ∧ out.status = .Running

/-- Reuse the real projected reads and writes of the reached instruction
prefixes. Fetch addresses and widths are checked against those same PCs. -/
def Trace (os : OS) (load : Load os.profile) (s : State) : Prop :=
  let k := publicKey os load s
  let trace := modeledTrace load.actualEntry s
  trace.map Prod.fst = (fetches os.profile k.entry).map Event.address ∧
  trace.filterMap (fun e => e.2.1.map (fun r => Event.mk .read r.1 r.2) <|>
    e.2.2.map (fun w => Event.mk .write w.1 w.2)) = dataAccesses os.profile k

def ordinary : Instr → Bool
  | .ldr .W32 .B8 false (.gpr _) (.Offset (.gpr 0) _) => true
  | .bitfield .W32 .UBFM (.gpr _) (.gpr _) _ _ => true
  | .logicalShift .W32 .ORR (.gpr _) (.gpr _) (.gpr _) .LSL _ => true
  | .str .X64 (.gpr _) (.Offset (.gpr 1) 0) => true
  | .moveWide .W64 .MOVZ (.gpr 0) 0 0 => true
  | .ret (.gpr 30) => true
  | _ => false

def requirementsFor (os : OS) : Baseline.Requirements := Contract.requirements
  { image := imageBytes
    status := All os fun load s => IsRunning (executeDecoded load.actualEntry s)
    capacity := All os fun load s =>
      (executeDecoded load.actualEntry s).readReg64 (.gpr 0) ≠ 1
    output := ReferenceGuarantee
    independence := PriorIndependent
    rollback := All os fun load s =>
      let out := executeDecoded load.actualEntry s
      out.readReg64 (.gpr 0) ≠ 0 → out.mem = s.mem
    commits := All os fun load s => ExactEffectAt load.actualEntry s
    footprint := All os fun load s => Footprint os.profile (publicKey os load s) ∧
      Trace os load s ∧ (∀ a, (∀ i, i < 8 → a ≠ s.readReg64 (.gpr 1) + BitVec.ofNat 64 i) →
        (executeDecoded load.actualEntry s).mem.read8 a = s.mem.read8 a)
    abi := CallGuarantee
    execution := All os fun load s =>
      CountedSteps (program load.actualEntry) os.profile.steps s (executeDecoded load.actualEntry s) ∧
      ∀ out, CountedSteps (program load.actualEntry) os.profile.steps s out →
        out = executeDecoded load.actualEntry s
    trace := All os (Trace os)
    disclosure := ReferenceGuarantee ∧ ExactEffect
    timing := All os fun load s => Trace os load s ∧ ∀ timing env other,
      publicKey os load s = publicKey os load other →
      duration timing env os.profile (publicKey os load s) = duration timing env os.profile (publicKey os load other)
    interaction := instructions.all ordinary = true }
where
  ExactEffectAt base s :=
    (executeDecoded base s).mem = s.mem.write64 (s.readReg64 (.gpr 1)) (referenceValue s) ∧
    IsRunning (executeDecoded base s)

def LinuxExpected : Prop := Baseline.Equal (requirementsFor .linux)
def WindowsExpected : Prop := Baseline.Equal (requirementsFor .windows)
def MacosExpected : Prop := Baseline.Equal (requirementsFor .macos)

end Quic.Get24.ARM64
