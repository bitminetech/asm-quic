import Expected.QuicSlotARM64Fetch
import Expected.QuicSlotArithmetic

namespace Quic.Slot.ARM64

open Arm64

def slot (s : State) : Word :=
  candidate (readInput s 0) (readInput s 2) (readInput s 3)

def candidateAddr (s : State) : Word := s.readReg64 (.gpr 4) + slot s

def project (s : State) (off : Word) : Header :=
  let address := s.readReg64 (.gpr 4) + off
  ⟨s.mem.read32 address, s.mem.read32 (address + 4)⟩

def desired (s : State) : Word :=
  result (readInput s 0) (readInput s 1) (readInput s 2) (readInput s 3) (project s)

def InRange (s : State) : Prop := index (readInput s 3) < (readInput s 1).toNat
def Current (s : State) : Prop := (project s (slot s)).generation = generation (readInput s 3)
def Vacant (s : State) : Prop := (project s (slot s)).inUse = 0

instance (s : State) : Decidable (InRange s) := inferInstanceAs (Decidable (_ < _))
instance (s : State) : Decidable (Current s) := inferInstanceAs (Decidable (_ = _))
instance (s : State) : Decidable (Vacant s) := inferInstanceAs (Decidable (_ = _))

structure Entry (base : Word) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  loaded : HasImage base s.mem
  tableReadable : s.mem.canRead (s.readReg64 (.gpr 0)) 8 = true
  countReadable : s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true
  strideReadable : s.mem.canRead (s.readReg64 (.gpr 2)) 8 = true
  handleReadable : s.mem.canRead (s.readReg64 (.gpr 3)) 8 = true
  generationReadable : InRange s → s.mem.canRead (candidateAddr s) 4 = true
  flagReadable : InRange s → Current s → s.mem.canRead (candidateAddr s + 4) 4 = true
  outputWritable : s.mem.canWrite (s.readReg64 (.gpr 5)) 8 = true
  outputCode : ∀ i j, i < 76 → j < 8 →
    base + BitVec.ofNat 64 i ≠ s.readReg64 (.gpr 5) + BitVec.ofNat 64 j

def executionPath (s : State) : List Nat :=
  if InRange s then
    if Current s then
      if Vacant s then [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]
      else [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18]
    else [0,1,2,3,4,5,6,7,8,9,10,11,12,15,16,17,18]
  else [0,1,2,3,4,15,16,17,18]

def expectedObservation (base : Word) (s : State) (i : Nat) : Observation :=
  (base + BitVec.ofNat 64 (4 * i),
    match i with
    | 0 => some (s.readReg64 (.gpr 3), 8)
    | 1 => some (s.readReg64 (.gpr 1), 8)
    | 5 => some (s.readReg64 (.gpr 2), 8)
    | 7 => some (s.readReg64 (.gpr 0), 8)
    | 10 => some (candidateAddr s, 4)
    | 13 => some (candidateAddr s + 4, 4)
    | _ => none,
    if i = 16 then some (s.readReg64 (.gpr 5), 8) else none)

def expectedTrace (base : Word) (s : State) : List Observation :=
  (executionPath s).map (expectedObservation base s)

def Complete (base : Word) (s : State) (trace : List Observation) (t : State) : Prop :=
  trace.length = (executionPath s).length ∧ Fetched (program base) s trace t

def ReturnEffects (s t : State) : Prop :=
  t.mem = s.mem.write64 (s.readReg64 (.gpr 5)) (desired s) ∧
  t.readReg64 (.gpr 0) = 0 ∧ t.pc = s.readReg64 (.gpr 30) ∧
  t.sp = s.sp ∧ t.status = .Running ∧
  ∀ i : BitVec 5, i ≠ 0 → i ≠ 3 → i ≠ 6 → i ≠ 7 → i ≠ 8 → t.regs.read i = s.regs.read i

def CompleteExpected : Prop := ∀ base s, Entry base s →
  (∃ t, Complete base s (expectedTrace base s) t) ∧
  ∀ trace t, Complete base s trace t → trace = expectedTrace base s ∧ ReturnEffects s t

def RunExpected : Prop := ∀ base s, Entry base s →
  ∃ trace t, Fetched (program base) s trace t ∧
    trace = expectedTrace base s ∧ ReturnEffects s t

end Quic.Slot.ARM64
