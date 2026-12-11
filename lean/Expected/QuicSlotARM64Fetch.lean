import Expected.QuicSlotARM64

namespace Quic.Slot.ARM64

open Arm64

def observe (s : State) (i : Instr) :
    Word × Option (Word × Nat) × Option (Word × Nat) :=
  (s.pc,
    match i with
    | .ldr _ width _ _ (.Offset base offset) => some (s.readReg64 base + offset, width.bytes)
    | _ => none,
    match i with
    | .str width _ (.Offset base offset) => some (s.readReg64 base + offset, width.bytes)
    | _ => none)

abbrev Observation := Word × Option (Word × Nat) × Option (Word × Nat)

inductive Fetched (p : Program) : State → List Observation → State → Prop
  | done (s : State) : Fetched p s [] s
  | next {s t : State} {events : List Observation} {i : Instr} :
      s.status = .Running → p.fetchMem s.mem s.pc = some i →
      Fetched p (p.evalInst i s) events t →
      Fetched p s (observe s i :: events) t

def HasImage (base : Word) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := base + BitVec.ofNat 64 (4 * i.val)
    a.toNat % 4 = 0 ∧ m.canExec a 4 = true ∧ m.read32 a = words[i.val]

def instructionsAt (i : Fin words.length) : Instr :=
  instructions[i.val]?.getD .nop

/-- A scheduled run records each pre-instruction state and checks its PC,
    permissions, fetched word and running status. Its machine effects are
    supplied by the pinned ARM64 model. -/
def Trace (base : Word) : State → List (Fin words.length) → List Observation
  | _, [] => []
  | s, i :: rest =>
      observe s (instructionsAt i) ::
      Trace base ((program base).evalInst (instructionsAt i) s) rest

def Admits (base : Word) : State → List (Fin words.length) → Prop
  | _, [] => True
  | s, i :: rest =>
      s.status = .Running ∧ s.pc = base + BitVec.ofNat 64 (4 * i.val) ∧ HasImage base s.mem ∧
      Admits base ((program base).evalInst (instructionsAt i) s) rest

def LiftExpected : Prop :=
  ∀ base s sites, Admits base s sites →
    Fetched (program base) s (Trace base s sites) (eval (program base) s (sites.map Fin.val))

/-- The sole output store cannot invalidate a fetched instruction word. -/
def PreservedImageExpected : Prop :=
  ∀ base m output value, HasImage base m →
    (∀ i j, i < 76 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) →
    HasImage base (m.write64 output value)

end Quic.Slot.ARM64
