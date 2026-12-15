import Expected.QuicSlotRVRun

noncomputable section
namespace Quic.Slot.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

abbrev Observation := Word × Option (Word × Nat) × Option (Word × Nat)

/-- Interpret the memory operands of each decoded instruction at its
pre-retirement register file. Unrecognized addressing modes fail closed. -/
def dataAt (s : RAMMachine) (ins : instruction) (read write : Option (Word × Nat)) : Prop :=
  match ins with
  | .C_LD (0, .Cregidx 5, _) => ∃ a, s.regs.get? .x13 = some a ∧ read = some (a,8) ∧ write = none
  | .LOAD (0, .Regidx 11, _, false, 8) => ∃ a, s.regs.get? .x11 = some a ∧ read = some (a,8) ∧ write = none
  | .LOAD (0, .Regidx 12, _, false, 8) => ∃ a, s.regs.get? .x12 = some a ∧ read = some (a,8) ∧ write = none
  | .LOAD (0, .Regidx 10, _, false, 8) => ∃ a, s.regs.get? .x10 = some a ∧ read = some (a,8) ∧ write = none
  | .LOAD (0, .Regidx 16, _, true, 4) => ∃ a, s.regs.get? .x16 = some a ∧ read = some (a,4) ∧ write = none
  | .LOAD (4, .Regidx 16, _, true, 4) => ∃ a, s.regs.get? .x16 = some a ∧ read = some (a+4,4) ∧ write = none
  | .STORE (0, _, .Regidx 15, 8) => ∃ a, s.regs.get? .x15 = some a ∧ read = none ∧ write = some (a,8)
  | .SHIFTIOP _ | .BTYPE _ | .MUL _ | .C_ADD _ | .RTYPE _ | .C_SRLI _ | .C_LI _ | .C_JR _ =>
    read = none ∧ write = none
  | _ => False

def event (m : LinuxMapping) (a : Arguments) (i : Nat) : Observation :=
  (sitePC a.base i,
    match i with
    | 0 => some (a.handlePtr, 8)
    | 2 => some (a.countPtr, 8)
    | 18 => some (a.stridePtr, 8)
    | 26 => some (a.tablePtr, 8)
    | 36 => some (candidateAddr m a, 4)
    | 46 => some (candidateAddr m a + 4, 4)
    | _ => none,
    if i = 56 then some (a.output, 8) else none)

def Operands (m : LinuxMapping) (a : Arguments) (s : RAMMachine) (i : Nat) : Prop :=
  match decodedSites.find? (fun row => row.1 == i) with
  | some (_, _, ins) => dataAt s ins (event m a i).2.1 (event m a i).2.2
  | none => False

inductive Audited (m : LinuxMapping) (a : Arguments) : RAMMachine → List Nat → RAMMachine → Prop
  | done (s) : Audited m a s [] s
  | next {s t u i rest} (pc : s.regs.get? .PC = some (sitePC a.base i))
      (operands : Operands m a s i)
      (step : (retireFetched executeSite).run s = .ok true t) (tail : Audited m a t rest u) :
      Audited m a s (i :: rest) u

def AuditedExpected : Prop := ∀ mapping initial a footprint scope,
  Context mapping initial a footprint scope →
  ∃ t, (retireSteps (executionPath mapping a).length).run initial = .ok true t ∧
    (retirePath a.base (executionPath mapping a)).run initial = .ok true t ∧
    Audited mapping a initial (executionPath mapping a) t ∧
    t.mem = (patchWord initial a.physical (desired mapping a)).mem ∧
    t.regs.get? .x10 = some 0 ∧ t.regs.get? .PC = some a.target ∧
    ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x5 → reg ≠ .x10 →
      reg ≠ .x13 → reg ≠ .x16 → reg ≠ .x17 → t.regs.get? reg = initial.regs.get? reg

end Quic.Slot.RISCV64
