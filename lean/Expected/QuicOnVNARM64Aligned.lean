import Expected.QuicOnVNARM64

namespace Quic.OnVN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

def prefixWords : List (BitVec 32) := [0xf9400443, 0x8b030000]

def offsetWord (s : State) : Word := s.mem.read64 (atOffset (reg s 2) 8)

def alignedInput (s : State) : Word × Word := (reg s 0, offsetWord s)

def afterPrefix (s : State) : State :=
  (((s.writeReg64 (.gpr 3) (offsetWord s)).writeReg64 (.gpr 0)
    (reg s 0 + offsetWord s)).setPC (atOffset s.pc 8))

def alignedKey {p} (l : Load p) (s : State) : Public := key l (afterPrefix s)

structure AlignedLoaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  linkEntry : l.linkedEntry = alignedLinkedEntry os.profile
  linkCall : l.linkedCall = linkedCall os.profile
  pc : s.pc = l.actualEntry
  image : ∀ i : Fin prefixWords.length,
    let a := site l.actualEntry i.val
    a.toNat % 4 = 0 ∧ s.mem.canExec a 4 = true ∧ s.mem.read32 a = prefixWords[i.val]
  offsetRead : s.mem.canRead (atOffset (reg s 2) 8) 8 = true
  geometry : ∃ accessible,
    AlignedGeometry os.profile (alignedKey l s) (alignedInput s).1 (alignedInput s).2 accessible ∧
    (∀ i < accessible, s.mem.canRead (atOffset (reg s 0) i) 1 = true) ∧
    ∃ outside, AlignedBorrowed os.profile (alignedKey l s) (alignedInput s).1 accessible outside
  body : ∃ sub : Load os.profile, sub.actualEntry = atOffset l.actualEntry 8 ∧
    sub.actualCall = l.actualCall ∧ Loaded os sub (afterPrefix s)

def prefixProgram (base : Word) : Program := Program.ofWords base prefixWords

def AlignedSteps {p} (l : Load p) (s : State) (events : List Observation) (t : State) : Prop :=
  ∃ i j middle body tail,
    s.pc = l.actualEntry ∧ s.pc ≠ returnAddress l ∧ s.status = .Running ∧
    (prefixProgram l.actualEntry).fetchMem s.mem s.pc = some i ∧
    middle = (prefixProgram l.actualEntry).evalInst i s ∧
    middle.pc = atOffset l.actualEntry 4 ∧ middle.pc ≠ returnAddress l ∧
    middle.status = .Running ∧
    (prefixProgram l.actualEntry).fetchMem middle.mem middle.pc = some j ∧
    body = (prefixProgram l.actualEntry).evalInst j middle ∧
    Steps (atOffset l.actualEntry 8) (returnAddress l) body tail t ∧
    events = observe i s :: observe j middle :: tail

def alignedMachine (os : OS) : Machine os.profile :=
  (machine os).WithPrefix ((prefixWords.flatMap Program.wordToBytesLE).map UInt8.ofBitVec)
    (AlignedLoaded os) alignedKey AlignedSteps

def LinuxAlignedEqual : Prop := Baseline.Equal ((alignedMachine .linux).AlignedRequirements alignedInput)
def MacosAlignedEqual : Prop := Baseline.Equal ((alignedMachine .macos).AlignedRequirements alignedInput)
def WindowsAlignedEqual : Prop := Baseline.Equal ((alignedMachine .windows).AlignedRequirements alignedInput)

end Quic.OnVN.ARM64
