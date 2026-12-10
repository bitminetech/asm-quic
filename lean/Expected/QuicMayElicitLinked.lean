import Expected.QuicMayElicit
import Expected.QuicRingFreeContract

namespace Quic.MayElicit

open Quic.Put24.Contract Quic.RingFree.Registered

structure Coordinates where
  gate : Word
  ring : Word
  call : Word

/-- Linked virtual addresses from the independently extracted development runners. -/
def coordinates : Profile → Coordinates
  | .linuxX86 => ⟨0x2435f0, 0x23f0f0, 0x243611⟩
  | .windowsX86 => ⟨0x14001efb0, 0x14001aab0, 0x14001efd1⟩
  | .macosX86 => ⟨0x100014cc0, 0x1000107c0, 0x100014ce1⟩
  | .linuxArm => ⟨0x253340, 0x24ee10, 0x253358⟩
  | .windowsArm => ⟨0x14001cf50, 0x140018a20, 0x14001cf68⟩
  | .macosArm => ⟨0x100014060, 0x10000fb30, 0x100014078⟩
  | .linuxRV => ⟨0x577d0, 0x53c90, 0x577e0⟩

def callOffset : Profile → Word
  | .linuxX86 | .windowsX86 | .macosX86 => 33
  | .linuxArm | .windowsArm | .macosArm => 24
  | .linuxRV => 16

/-- The output of the nested call lives in the gate's temporary frame, whose
    address is given relative to the gate's original entry stack pointer. -/
def ringSlotBelowEntry : Profile → Word
  | .linuxX86 | .windowsX86 | .macosX86 => 16
  | .linuxArm | .windowsArm | .macosArm => 8
  | .linuxRV => 24

def RingEntry (m : Machine p) (load : Load p) (s : m.State) (gateSP connection : Word)
    (input : Input) : Prop :=
  m.admitted load s ∧
  load.linkedEntry = (coordinates p).ring ∧
  load.linkedCall = (coordinates p).call ∧
  (m.publicKey load s).input = connection ∧
  (m.publicKey load s).stack = gateSP - 64 ∧
  (m.publicKey load s).output = gateSP - ringSlotBelowEntry p ∧
  m.count s = input.sentCount.toBitVec ∧
  m.capacity s = input.sentCapacity.toBitVec

/-- Composition begins at the actual fetched callee entry. The nested call
    retires and resumes in the gate. Its complete output supplies the word
    used by the gate's remaining arithmetic. The gate's outer prologue and
    suffix execution are separate proof obligations. -/
def ExpectedLinked (m : Machine p) (evaluate : Input → Word → Word) : Prop :=
  ∀ load s gateSP connection input, RingEntry m load s gateSP connection input →
    ((coordinates p).gate + load.slide) + callOffset p = load.actualCall ∧
    load.actualCall + load.displacement = load.actualEntry ∧
    ∃ t ring, m.fetched load s (trace p (m.publicKey load s)) t ∧
      m.returned load s t ∧ m.status t = some 0 ∧
      m.memory t = m.store s ring ∧
      (∀ i, i < 8 → m.outputBytes s t i = some ((ring >>> (8 * i)).setWidth 8)) ∧
      evaluate input ring = (decisionWord input).toBitVec

end Quic.MayElicit
