import Expected.QuicTlsAppendARM64
import Expected.QuicTlsAppendAligned

namespace Quic.TlsAppend.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

def prefixWords : List (BitVec 32) := [0xf9400443, 0x8b030021]

def prefixImage : List UInt8 :=
  (prefixWords.flatMap Program.wordToBytesLE).map UInt8.ofBitVec

def prefixProgram (base : Address) : Program := Program.ofWords base prefixWords

def offsetWord (s : State) : Address := s.cpu.mem.read64 (atOffset (reg s.cpu 2) 8)

def midway (s : State) : Arm64.State :=
  (s.cpu.writeReg64 (g 3) (offsetWord s)).setPC (atOffset s.cpu.pc 4)

def afterPrefix (s : State) : State :=
  {s with cpu := ((midway s).writeReg64 (g 1) (reg s.cpu 1 + offsetWord s)).setPC (atOffset s.cpu.pc 8)}

def alignedKey {os : OS} (l : Load os.profile) (s : State) : Public :=
  {key l (afterPrefix s) with
    extent := (offsetWord s).toNat + s.extent,
    sourceBase := some (reg s.cpu 1), sourceOffset := (offsetWord s).toNat}

structure AlignedLoaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  identity : l.linkedEntry = alignedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  pc : s.cpu.pc = l.actualEntry
  image : ∀ i : Fin prefixWords.length,
    let a := site l.actualEntry i.val
    a.toNat % 4 = 0 ∧ s.cpu.mem.canExec a 4 = true ∧ s.cpu.mem.read32 a = prefixWords[i.val]
  offsetRead : s.cpu.mem.canRead (atOffset (reg s.cpu 2) 8) 8 = true
  geometry : AlignedGeometry os.profile (alignedKey (os := os) l s)
  borrowed : AlignedBorrowed os.profile (alignedKey (os := os) l s) s.outside
  windowRead : ∀ i < (alignedKey (os := os) l s).extent,
    s.cpu.mem.canRead (atOffset (reg s.cpu 1) i) 1 = true
  body : ∃ sub : Load os.profile, sub.actualEntry = atOffset l.actualEntry 8 ∧
    sub.actualCall = l.actualCall ∧ Loaded os sub (afterPrefix s)

def AlignedRun {os : OS} (l : Load os.profile) (s : State) (events : List Access) (t : State) : Prop :=
  ∃ i j middle mid tail,
    s.cpu.pc = l.actualEntry ∧ s.cpu.pc ≠ continuation l ∧ s.cpu.status = .Running ∧
    (prefixProgram l.actualEntry).fetchMem s.cpu.mem s.cpu.pc = some i ∧
    middle = (prefixProgram l.actualEntry).evalInst i s.cpu ∧
    middle.pc = atOffset l.actualEntry 4 ∧ middle.pc ≠ continuation l ∧ middle.status = .Running ∧
    (prefixProgram l.actualEntry).fetchMem middle.mem middle.pc = some j ∧
    mid = (prefixProgram l.actualEntry).evalInst j middle ∧
    Steps (atOffset l.actualEntry 8) (continuation l) mid tail t.cpu ∧
    t.extent = s.extent ∧ t.outside = s.outside ∧ events = observe i s.cpu :: observe j middle :: tail

def registered (os : OS) : Model os.profile :=
  alignedModel (machine os) prefixImage (AlignedLoaded os) (alignedKey (os := os)) (AlignedRun (os := os))

def LinuxAlignedExpected : Prop := Equal (requirements (registered .linux))
def WindowsAlignedExpected : Prop := Equal (requirements (registered .windows))
def MacosAlignedExpected : Prop := Equal (requirements (registered .macos))

end Quic.TlsAppend.ARM64
