import Expected.QuicMayElicitARM64Exit
import Expected.QuicMayElicit

namespace Quic.MayElicit.ARM64Frame

open Arm64
open Quic.RingFree.ARM64 (CountedSteps)

/-- Arguments saved by the prefix, viewed at the ring return PC. -/
def saved (s : State) (offset : Word) : Word := s.mem.read64 (s.sp + offset)

def resumeInput (s : State) : Input where
  sentCount := .ofBitVec (s.mem.read64 (saved s 16 + 0x8a8))
  sentCapacity := .ofBitVec (s.mem.read64 (saved s 16 + 0x898))
  inFlight := .ofBitVec (s.mem.read64 (saved s 16 + 0x8b0))
  congestionWindow := .ofBitVec (s.mem.read64 (saved s 16 + 0x8b8))
  packetFlags := .ofBitVec (s.mem.read64 (saved s 24))
  referenceCount := .ofBitVec (s.mem.read64 (saved s 24 + 8))
  spaceFlags := .ofBitVec (s.mem.read64 (saved s 32))
  needsReference := .ofBitVec (s.mem.read64 (saved s 40))

structure Resume (base : Word) (s : State) : Prop where
  pc : s.pc = base + 28
  running : s.status = .Running
  aligned : s.spAligned = true
  stack : ∀ off ∈ [16, 24, 32, 40, 48], s.mem.canRead (s.sp + off) 8 = true
  packet : s.mem.canRead (saved s 24) 8 = true
  refs : s.mem.canRead (saved s 24 + 8) 8 = true
  space : s.mem.canRead (saved s 32) 8 = true
  needs : s.mem.canRead (saved s 40) 8 = true
  flight : s.mem.canRead (saved s 16 + 0x8b0) 8 = true
  window : s.mem.canRead (saved s 16 + 0x8b8) 8 = true
  image : ∀ i : Fin 25,
    let pc := base + BitVec.ofNat 64 (28 + 4 * i.val)
    pc.toNat % 4 = 0 ∧ s.mem.canExec pc 4 = true ∧ s.mem.read32 pc = words[7 + i.val]!

/-- The middle block preserves the frame and prepares the actual epilogue.
The dataflow implication consumes the ring result at the private stack slot. -/
def MiddleExpected : Prop :=
  ∀ base s, Resume base s →
    ∃ t, CountedSteps (program base) 25 s t ∧ t.status = .Running ∧
      t.pc = base + 128 ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ reg t 4 = saved s 48 ∧ abi t = abi s ∧
      (RingCutpoint (resumeInput s) (saved s 56) →
        exitWord t = (decisionWord (resumeInput s)).toBitVec)

/-- Resources still owned by the caller after the nested return. -/
structure SuffixEntry (base : Word) (s : State) : Prop extends Resume base s where
  ringReadable : s.mem.canRead (s.sp + 56) 8 = true
  frameReadable : s.mem.canRead s.sp 8 = true
  returnReadable : s.mem.canRead (s.sp + 8) 8 = true
  outputWritable : s.mem.canWrite (saved s 48) 8 = true
  frameSeparate : ∀ i j, i < 8 → j < 16 →
    saved s 48 + BitVec.ofNat 64 i ≠ s.sp + BitVec.ofNat 64 j
  codeSeparate : ∀ i j, i < 8 → j < 24 →
    saved s 48 + BitVec.ofNat 64 i ≠ base + 128 + BitVec.ofNat 64 j
  tailImage : ∀ i : Fin 6,
    let pc := base + 128 + BitVec.ofNat 64 (4 * i.val)
    pc.toNat % 4 = 0 ∧ s.mem.canExec pc 4 = true ∧ s.mem.read32 pc = words[32 + i.val]!

def SuffixExpected : Prop :=
  ∀ base s, SuffixEntry base s → RingCutpoint (resumeInput s) (saved s 56) →
    ∃ t, CountedSteps (program base) 31 s t ∧ t.status = .Running ∧
      t.mem = s.mem.write64 (saved s 48) (decisionWord (resumeInput s)).toBitVec ∧
      t.sp = s.sp + 64 ∧ reg t 29 = s.mem.read64 s.sp ∧ reg t 30 = s.mem.read64 (s.sp + 8) ∧
      reg t 0 = 0 ∧ t.pc = s.mem.read64 (s.sp + 8) ∧ abi t = abi s

end Quic.MayElicit.ARM64Frame
