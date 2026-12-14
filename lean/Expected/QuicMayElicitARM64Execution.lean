import Expected.QuicMayElicitARM64Middle
import Expected.QuicRingFreeARM64Baseline

namespace Quic.MayElicit.ARM64Frame

open Arm64 Quic.Put24.Contract
open Quic.RingFree.ARM64 (OS CountedSteps LoadedEntry HasImage)

def entryInput (s : State) : Input where
  sentCount := .ofBitVec (s.mem.read64 (reg s 0 + 0x8a8))
  sentCapacity := .ofBitVec (s.mem.read64 (reg s 0 + 0x898))
  inFlight := .ofBitVec (s.mem.read64 (reg s 0 + 0x8b0))
  congestionWindow := .ofBitVec (s.mem.read64 (reg s 0 + 0x8b8))
  packetFlags := .ofBitVec (s.mem.read64 (reg s 1))
  referenceCount := .ofBitVec (s.mem.read64 (reg s 1 + 8))
  spaceFlags := .ofBitVec (s.mem.read64 (reg s 2))
  needsReference := .ofBitVec (s.mem.read64 (reg s 3))

def inputs (s : State) : List Word :=
  [reg s 0 + 0x8a8, reg s 0 + 0x898, reg s 0 + 0x8b0, reg s 0 + 0x8b8,
   reg s 1, reg s 1 + 8, reg s 2, reg s 3]

def frameSlots : List Word := [0, 8, 16, 24, 32, 40, 48, 56]

def Apart (a : Word) (n : Nat) (b : Word) (m : Nat) : Prop :=
  ∀ i j, i < n → j < m → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

/-- Static addresses and memory grants at gate entry. No post-spill or
post-call memory values are part of these assumptions. -/
structure ExecutionEntry (os : OS) (load : Load os.profile) (base : Word) (s : State)
    : Prop extends Entry base s where
  target : load.actualEntry = base - 0x5c70
  branch : load.actualCall = base + 24
  ringImage : HasImage load.actualEntry s.mem
  gateImage : ∀ i : Nat, 7 ≤ i → i < 38 →
    let pc := base + BitVec.ofNat 64 (4 * i)
    pc.toNat % 4 = 0 ∧ s.mem.canExec pc 4 = true ∧ s.mem.read32 pc = words[i]!
  frameAligned : (frameBase s).toNat % 16 = 0
  connAligned : (reg s 0).toNat % 8 = 0
  slotAligned : (frameBase s + 56).toNat % 8 = 0
  connExtent : (Baseline.Region.mk (reg s 0) 2240).Valid
  slotExtent : (Baseline.Region.mk (frameBase s + 56) 8).Valid
  ringExtent : (Baseline.Region.mk load.actualEntry 28).Valid
  callExtent : (Baseline.Region.mk load.actualCall 8).Valid
  slotCall : (Baseline.Region.mk (frameBase s + 56) 8).Disjoint ⟨load.actualCall, 8⟩
  slotConn : Apart (frameBase s + 56) 8 (reg s 0) 2224
  frameRing : Apart (frameBase s) 64 load.actualEntry 28
  frameGate : Apart (frameBase s) 64 base 152
  frameData : ∀ p ∈ inputs s, Apart (frameBase s) 64 p 8
  dataReads : ∀ p ∈ inputs s, s.mem.canRead p 8 = true
  frameReads : ∀ k ∈ frameSlots, s.mem.canRead (frameBase s + k) 8 = true
  slotWrite : s.mem.canWrite (frameBase s + 56) 8 = true
  outputWrite : s.mem.canWrite (reg s 4) 8 = true
  outFrame : Apart (reg s 4) 8 (frameBase s) 64
  outGate : Apart (reg s 4) 8 base 152

def afterRing (s : State) : Memory :=
  (memAt s 7).write64 (frameBase s + 56)
    (Quic.RingFree.available (entryInput s).sentCount (entryInput s).sentCapacity).toBitVec

def ExecutionExpected (os : OS) : Prop :=
  ∀ load base s, ExecutionEntry os load base s →
    ∃ c r t, CountedSteps (program base) 7 s c ∧ LoadedEntry os load c ∧
      CountedSteps (Quic.RingFree.ARM64.program load.actualEntry) 7 c r ∧
      CountedSteps (program base) 31 r t ∧ t.status = .Running ∧
      t.mem = (afterRing s).write64 (reg s 4) (decisionWord (entryInput s)).toBitVec ∧
      t.sp = s.sp ∧ reg t 29 = reg s 29 ∧ reg t 30 = reg s 30 ∧
      reg t 0 = 0 ∧ t.pc = reg s 30 ∧ abi t = abi s

def LinuxExecution := ExecutionExpected .linux
def WindowsExecution := ExecutionExpected .windows
def MacosExecution := ExecutionExpected .macos

end Quic.MayElicit.ARM64Frame
