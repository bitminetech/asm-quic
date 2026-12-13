import Expected.QuicDerTakeARM64Baseline
import Expected.QuicDerTakeAligned

namespace Quic.DerTake.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

def prefixWords : List (BitVec 32) := [0xf9400449, 0x8b090000]

def prefixImage : List UInt8 :=
  (prefixWords.flatMap Program.wordToBytesLE).map UInt8.ofBitVec

def prefixProgram (base : Address) : Program := Program.ofWords base prefixWords [] noSyscalls

def offsetWord (s : State) : Address := s.mem.read64 (address (count s) 8)

def afterPrefix (s : State) : State :=
  (((s.writeReg64 .x9 (offsetWord s)).writeReg64 .x0
    (input s + offsetWord s)).setPC (address s.pc 8))

def alignedKey {os : OS} (l : Load os.profile) (s : State) : Public :=
  key (os := os) l (afterPrefix s)

structure AlignedLoaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  pc : s.pc = l.actualEntry
  image : ∀ i : Fin prefixWords.length,
    let a := site l.actualEntry i.val
    a.toNat % 4 = 0 ∧ s.mem.canExec a 4 = true ∧ s.mem.read32 a = prefixWords[i.val]
  offsetRead : s.mem.canRead (address (count s) 8) 8 = true
  geometry : ∃ accessible,
    AlignedGeometry os.profile (alignedKey (os := os) l s) (input s) (offsetWord s) accessible ∧
    (∀ i < accessible, s.mem.canRead (address (input s) i) 1 = true)
  body : ∃ sub : Load os.profile, sub.actualEntry = address l.actualEntry 8 ∧
    sub.actualCall = l.actualCall ∧ Loaded os sub (afterPrefix s)

def AlignedRun {os : OS} (l : Load os.profile) (s : State) (events : List Access) (t : State) : Prop :=
  ∃ i j middle mid tail,
    s.pc = l.actualEntry ∧ s.pc ≠ callReturn l ∧ s.status = .Running ∧
    (prefixProgram l.actualEntry).fetchMem s.mem s.pc = some i ∧
    middle = (prefixProgram l.actualEntry).evalInst i s ∧
    middle.pc = address l.actualEntry 4 ∧ middle.pc ≠ callReturn l ∧ middle.status = .Running ∧
    (prefixProgram l.actualEntry).fetchMem middle.mem middle.pc = some j ∧
    mid = (prefixProgram l.actualEntry).evalInst j middle ∧
    Executes (address l.actualEntry 8) tail mid t ∧ t.pc = callReturn l ∧
    (∀ e ∈ tail, e.pc ≠ callReturn l) ∧ events = observe i s :: observe j middle :: tail

def AlignedFrame (s t : State) : Prop :=
  (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 6#5 → i ≠ 7#5 →
    i ≠ 8#5 → i ≠ 9#5 → t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem } = s

def alignedModel (os : OS) : Model os.profile :=
  withPrefix (registered os) prefixImage (AlignedLoaded os) (alignedKey (os := os))
    (AlignedRun (os := os)) fun l s t =>
      t.pc = callReturn l ∧ t.status = .Running ∧ AlignedFrame s t

def LinuxAlignedExpected : Prop := Equal (requirements (alignedModel .linux))
def WindowsAlignedExpected : Prop := Equal (requirements (alignedModel .windows))
def MacosAlignedExpected : Prop := Equal (requirements (alignedModel .macos))

end Quic.DerTake.ARM64
