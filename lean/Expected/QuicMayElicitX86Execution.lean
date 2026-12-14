import Expected.QuicMayElicitX86Frame
import Expected.QuicMayElicitX86Middle
import Expected.QuicRingFreeX86Baseline

namespace Quic.MayElicit.X86Frame

open X86 Quic.Put24.Contract
open Quic.RingFree.X86_64 (OS LoadedEntry memoryImage byteImage runFetched)

def entryInput (s : Cpu) : Input where
  sentCount := .ofBitVec (s.mem.readSize .q (s.regs.rdi + 0x8a8))
  sentCapacity := .ofBitVec (s.mem.readSize .q (s.regs.rdi + 0x898))
  inFlight := .ofBitVec (s.mem.readSize .q (s.regs.rdi + 0x8b0))
  congestionWindow := .ofBitVec (s.mem.readSize .q (s.regs.rdi + 0x8b8))
  packetFlags := .ofBitVec (s.mem.readSize .q s.regs.rsi)
  referenceCount := .ofBitVec (s.mem.readSize .q (s.regs.rsi + 8))
  spaceFlags := .ofBitVec (s.mem.readSize .q s.regs.rdx)
  needsReference := .ofBitVec (s.mem.readSize .q s.regs.rcx)

def inputs (s : Cpu) : List Val :=
  [s.regs.rdi + 0x8a8, s.regs.rdi + 0x898, s.regs.rdi + 0x8b0,
   s.regs.rdi + 0x8b8, s.regs.rsi, s.regs.rsi + 8, s.regs.rdx, s.regs.rcx,
   s.regs.rsp]

def Apart (a : Val) (n : Nat) (b : Val) (m : Nat) : Prop :=
  ∀ i j, i < n → j < m → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

def slot (s : Cpu) := frame s + 40
def link (s : Cpu) := s.regs.rsp - 64

structure Grants where
  read : Val → Prop
  write : Val → Prop
  exec : Val → Prop

/-- Only code, input and stack conditions at the original ABI entry. -/
structure ExecutionEntry (os : OS) (load : Load os.profile) (base : Val) (g : Grants)
    (s : Cpu) : Prop extends Entry base s where
  target : load.actualEntry = base - 0x5dc0
  branch : load.actualCall = base + 33
  ringImage : memoryImage load.actualEntry s.mem = byteImage
  middleImage : ∀ i : Fin middleBytes.length,
    s.mem.read (base + 38 + BitVec.ofNat 64 i.val) = middleBytes[i.val].toBitVec
  exitImage : ∀ i : Fin exitBytes.length,
    s.mem.read (base + 38 + 109 + BitVec.ofNat 64 i.val) = exitBytes[i.val].toBitVec
  direction : s.flags.df = false
  callerReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  ringReturn : canonical (base + 38) = true
  connAligned : s.regs.rdi.toNat % 8 = 0
  slotAligned : (slot s).toNat % 8 = 0
  stackAligned : (link s).toNat % 16 = 8
  connExtent : (Baseline.Region.mk s.regs.rdi 2224).Valid
  slotExtent : (Baseline.Region.mk (slot s) 8).Valid
  linkExtent : (Baseline.Region.mk (link s) 8).Valid
  ringExtent : (Baseline.Region.mk load.actualEntry byteImage.length).Valid
  callExtent : (Baseline.Region.mk load.actualCall 9).Valid
  slotCall : (Baseline.Region.mk (slot s) 8).Disjoint ⟨load.actualCall, 9⟩
  connRead : ∀ i, i < 2224 → g.read (s.regs.rdi + BitVec.ofNat 64 i)
  stackRead : ∀ i, i < 64 → g.read (link s + BitVec.ofNat 64 i)
  stackWrite : ∀ i, i < 64 → g.write (link s + BitVec.ofNat 64 i)
  ringExec : ∀ i, i < byteImage.length → g.exec (load.actualEntry + BitVec.ofNat 64 i)
  gateExec : ∀ i, i < 162 → g.exec (base + BitVec.ofNat 64 i)
  slotConn : Apart s.regs.rdi 2224 (slot s) 8
  frameRing : Apart (link s) 64 load.actualEntry byteImage.length
  frameGate : Apart (link s) 64 base 162
  frameData : ∀ p ∈ inputs s, Apart (link s) 64 p 8
  outGate : Apart s.regs.r8 8 base 162
  outReturn : Apart s.regs.r8 8 s.regs.rsp 8

def afterRing (s : Cpu) : Mem :=
  (expectedMem s).writeSize .q (slot s)
    (Quic.RingFree.available (entryInput s).sentCount (entryInput s).sentCapacity).toBitVec

def ExecutionExpected (os : OS) : Prop :=
  ∀ load base g s, ExecutionEntry os load base g s →
    ∃ c r u t, fetched base s 8 = some c ∧ Nonempty (LoadedEntry os load c) ∧
      runFetched load.actualEntry c 7 = some r ∧ middleFetched (base + 38) r 24 = some u ∧
      exitFetched (base + 38 + 109) u 5 = some t ∧ t.ms = none ∧
      t.mem = (afterRing s).writeSize .q s.regs.r8 (decisionWord (entryInput s)).toBitVec ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0 ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧
      abi t = abi s

def LinuxExecution := ExecutionExpected .linux
def WindowsExecution := ExecutionExpected .windows
def MacosExecution := ExecutionExpected .macos

end Quic.MayElicit.X86Frame
