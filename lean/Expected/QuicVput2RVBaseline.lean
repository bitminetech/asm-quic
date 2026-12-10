import Expected.QuicVput2Contract
import Requirements.QuicVput2RISCV64Equal

noncomputable section
namespace Quic.Vput2.RISCV64Entry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.Vput2.RISCV64 Quic.Put24.Contract Contract

/-- The last word fetch includes the low half of alignment padding. -/
def fetchImage : List UInt8 := imageBytes.map (fun b => UInt8.ofNat b.toNat) ++ [0x13, 0x00]

structure LoadedEntry (load : Load .linuxRV) (c : Context) (stack : Address) : Prop where
  atEntry : c.pc = load.actualEntry
  entryAligned : c.pc.toNat % 4 = 0
  continuation : c.target = load.actualCall + 4
  continuationExtent : (Baseline.Region.mk load.actualCall 6).Valid
  stackValue : c.state.regs.get? .x2 = some stack
  stackAligned : stack.toNat % 16 = 0
  textExtent : (Baseline.Region.mk c.pc 24).Valid
  outputTextDisjoint : (Baseline.Region.mk c.pc 24).Disjoint (Baseline.Region.mk c.output 8)
  firstFetchHighHalf : c.firstHigh = 0x5693
  returnHighHalf : c.lastHigh = 0x0013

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
  [reached c 0 .x10, reached c 3 .x11, (reached c 4 .x11).map (· + 1)] =
    (Contract.dataAccesses .linuxRV (publicKey c stack)).map (fun e => some e.address)

def ExactEffect : Prop := ∀ c : Context,
  let out := final c
  out.choiceState = c.state.choiceState ∧ out.tags = c.state.tags ∧
  out.cycleCount = c.state.cycleCount ∧ out.sailOutput = c.state.sailOutput

def requirementsFor : Baseline.Requirements := Quic.Put24.Contract.requirements
  { image := fetchImage
    loading := LoadPreserved .linuxRV
    status := CallGuarantee
    capacity := All fun c _ => (final c).regs.get? .x10 ≠ some 1
    output := ReferenceGuarantee
    independence := PriorIndependent
    rollback := All fun c _ => (final c).regs.get? .x10 ≠ some 0 → (final c).mem = c.state.mem
    commits := ReferenceGuarantee ∧ CallGuarantee
    footprint := FrameGuarantee ∧ All (fun c stack => Contract.Footprint .linuxRV (publicKey c stack))
    abi := CallGuarantee ∧ ExactEffect ∧
      ∀ load c stack, LoadedEntry load c stack → (final c).regs.get? .PC = some (load.actualCall + 4)
    execution := Execution
    trace := All Projected ∧ PublicTrace
    disclosure := ReferenceGuarantee ∧ FrameGuarantee
    timing := All fun c stack => Projected c stack ∧ ∀ timing env other otherStack,
      publicKey c stack = publicKey other otherStack →
      Contract.duration timing env .linuxRV (publicKey c stack) = Contract.duration timing env .linuxRV (publicKey other otherStack)
    interaction := ExactEffect ∧ Coverage }

def LinuxExpected : Prop := Baseline.Equal requirementsFor

end Quic.Vput2.RISCV64Entry
