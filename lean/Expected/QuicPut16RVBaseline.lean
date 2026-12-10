import Expected.QuicPut16Contract
import Requirements.QuicPut16RISCV64Equal

noncomputable section
namespace Quic.Put16.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Contract

/-- The last word fetch includes the low half of alignment padding. -/
def fetchImage : List UInt8 := bytes ++ [0x13, 0x00]

structure LoadedEntry (load : Load .linuxRV) (c : Context) (stack : Address) : Prop where
  atEntry : c.pc = load.actualEntry
  entryAligned : c.pc.toNat % 4 = 0
  continuation : c.target = load.actualCall + 4
  continuationExtent : (Baseline.Region.mk load.actualCall 6).Valid
  stackValue : c.state.regs.get? .x2 = some stack
  stackAligned : stack.toNat % 16 = 0
  inputExtent : (Baseline.Region.mk c.input 8).Valid
  outputExtent : (Baseline.Region.mk c.output 2).Valid
  textExtent : (Baseline.Region.mk c.pc 24).Valid
  finalFetch : InitialFetchGranules c.mapping c.state (c.pc + 20#64) 0x8082 0x0013

def All (P : (c : Context) → Address → Prop) : Prop :=
  ∀ load c stack, LoadedEntry load c stack → P c stack

def publicKey (c : Context) (stack : Address) : Public :=
  ⟨c.pc, c.input, c.output, stack, c.target⟩

private def reached (c : Context) (n : Nat) (r : Register) : Option (RegisterType r) :=
  match (retireSteps n).run c.state with
  | .ok true s => s.regs.get? r
  | _ => none

def Projected (c : Context) (stack : Address) : Prop :=
  ((List.range 7).map (fun n => reached c n .PC)) = (observations c).1.map some ∧
  [reached c 0 .x10, reached c 2 .x11, reached c 3 .x10, (reached c 4 .x11).map (· + 1)] =
    (dataAccesses .linuxRV (publicKey c stack)).map (fun e => some e.address)

def ExactEffect : Prop := ∀ c : Context,
  let out := final c
  out.choiceState = c.state.choiceState ∧ out.tags = c.state.tags ∧
  out.cycleCount = c.state.cycleCount ∧ out.sailOutput = c.state.sailOutput

def requirementsFor : Baseline.Requirements := Contract.requirements
  { image := fetchImage
    loading := LoadPreserved .linuxRV
    status := CallGuarantee
    capacity := All fun c _ => (final c).regs.get? .x10 ≠ some 1
    output := ReferenceGuarantee
    independence := PriorIndependent
    rollback := All fun c _ => (final c).regs.get? .x10 ≠ some 0 → (final c).mem = c.state.mem
    commits := ReferenceGuarantee ∧ CallGuarantee
    footprint := FrameGuarantee ∧ All (fun c stack => Footprint .linuxRV (publicKey c stack))
    abi := CallGuarantee ∧ ExactEffect ∧
      ∀ load c stack, LoadedEntry load c stack → (final c).regs.get? .PC = some (load.actualCall + 4)
    execution := Execution
    trace := All Projected ∧ PublicTrace
    disclosure := ReferenceGuarantee ∧ FrameGuarantee
    timing := All fun c stack => Projected c stack ∧ ∀ timing env other otherStack,
      publicKey c stack = publicKey other otherStack →
      duration timing env .linuxRV (publicKey c stack) = duration timing env .linuxRV (publicKey other otherStack)
    interaction := ExactEffect ∧ Coverage }

def LinuxExpected : Prop := Baseline.Equal requirementsFor

end Quic.Put16.RISCV64
