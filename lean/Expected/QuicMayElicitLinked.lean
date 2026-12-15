import Expected.QuicMayElicit
import Expected.QuicRingFreeContract

namespace Quic.MayElicit

open Quic.Put24.Contract Quic.RingFree.Registered

structure Coordinates where
  gate : Word
  ring : Word
  call : Word

/-- Linked virtual addresses from the CI runners. -/
def coordinates : Profile → Coordinates
  | .linuxX86 => ⟨0x2499a0, 0x243be0, 0x2499c1⟩
  | .windowsX86 => ⟨0x140024070, 0x14001e2b0, 0x140024091⟩
  | .macosX86 => ⟨0x100019820, 0x100013a60, 0x100019841⟩
  | .linuxArm => ⟨0x257cb0, 0x252040, 0x257cc8⟩
  | .windowsArm => ⟨0x1400221b0, 0x14001c540, 0x1400221c8⟩
  | .macosArm => ⟨0x100018bd0, 0x100012f60, 0x100018be8⟩
  | .linuxRV => ⟨0x59510, 0x546c0, 0x59520⟩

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
