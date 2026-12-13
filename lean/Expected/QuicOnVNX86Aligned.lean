import Expected.QuicOnVNX86

namespace Quic.OnVN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

def prefixImage : List UInt8 := [0x48, 0x03, 0x7a, 0x08]

def prefixInstruction : Instr :=
  ⟨.bin .add .q (.reg .rdi) (.mem {base := some .rdx, disp := 8}), 4⟩

def prefixFetch (s : Cpu) : Option Instr :=
  let actual := (List.range 4).map (fun i => UInt8.ofBitVec (s.mem.read (atOffset s.rip i)))
  if actual = prefixImage then some prefixInstruction else none

def offsetWord (s : State) : Word := s.cpu.mem.readSize .q (atOffset s.cpu.regs.rdx 8)

def alignedInput (s : State) : Word × Word := (s.cpu.regs.rdi, offsetWord s)

def afterPrefix (s : State) : State :=
  let a := s.cpu.regs.rdi
  let b := offsetWord s
  {s with cpu := {s.cpu with
    regs := {s.cpu.regs with rdi := a + b}
    flags := Flags.add .q a b s.cpu.flags
    rip := atOffset s.cpu.rip 4}}

def alignedKey {p} (l : Load p) (s : State) : Public := key l (afterPrefix s)

def prefixObserve (s : Cpu) (i : Instr) : Observation :=
  match i.op with
  | .bin .add .q _ (.mem ea) =>
    ⟨⟨.fetch, s.rip, i.len⟩, some (ea.addr s (atOffset s.rip i.len), 8), none⟩
  | _ => observe i s

structure AlignedLoaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  linkEntry : l.linkedEntry = alignedLinkedEntry os.profile
  linkCall : l.linkedCall = linkedCall os.profile
  pc : s.cpu.rip = l.actualEntry
  image : ∀ j < prefixImage.length,
    s.cpu.mem.read (atOffset l.actualEntry j) = prefixImage[j]!.toBitVec ∧
    s.executable (atOffset l.actualEntry j) ∧ canonical (atOffset l.actualEntry j) = true
  descriptor : ∀ a, (alignedExtent (alignedKey l s)).Contains a → s.readable a ∧ canonical a = true
  geometry : ∃ accessible,
    AlignedGeometry os.profile (alignedKey l s) (alignedInput s).1 (alignedInput s).2 accessible ∧
    (∀ a, (datagramRegion (alignedInput s).1 accessible).Contains a → s.readable a ∧ canonical a = true) ∧
    ∃ outside, AlignedBorrowed os.profile (alignedKey l s) (alignedInput s).1 accessible outside
  body : ∃ sub : Load os.profile, sub.actualEntry = atOffset l.actualEntry 4 ∧
    sub.actualCall = l.actualCall ∧ Loaded os sub (afterPrefix s)

def AlignedSteps {p} (l : Load p) (s : State) (events : List Observation) (t : State) : Prop :=
  ∃ i body tail,
    s.cpu.rip = l.actualEntry ∧ s.cpu.rip ≠ returnAddress l ∧ s.cpu.ms = none ∧
    prefixFetch s.cpu = some i ∧ (∀ j < i.len, s.executable (atOffset s.cpu.rip j)) ∧
    body = {s with cpu := X86.step i s.cpu} ∧
    Steps (atOffset l.actualEntry 4) (returnAddress l) body tail t ∧
    events = prefixObserve s.cpu i :: tail

def alignedMachine (os : OS) : Machine os.profile :=
  (machine os).WithPrefix prefixImage
    (AlignedLoaded os) alignedKey AlignedSteps

def LinuxAlignedEqual : Prop := Baseline.Equal ((alignedMachine .linux).AlignedRequirements alignedInput)
def MacosAlignedEqual : Prop := Baseline.Equal ((alignedMachine .macos).AlignedRequirements alignedInput)
def WindowsAlignedEqual : Prop := Baseline.Equal ((alignedMachine .windows).AlignedRequirements alignedInput)

end Quic.OnVN.X86_64
