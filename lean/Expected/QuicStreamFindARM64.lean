import Expected.QuicStreamFindContract
import Models.QuicStreamFindARM64

namespace Quic.StreamFind.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

structure Invocation where
  cpu : State
  slots : List Slot
  count : Nat
  stateSize : Nat

def statePtr (s : State) := s.readReg64 (.gpr 0)
def headPtr (s : State) := s.readReg64 (.gpr 1)
def queryPtr (s : State) := s.readReg64 (.gpr 2)
def outputPtr (s : State) := s.readReg64 (.gpr 3)
def tableWord (s : State) := s.mem.read64 (statePtr s + 928)

def publicKey {os : OS} (load : Load os.profile) (s : Invocation) : Registered.Public :=
  ⟨load.actualEntry, load.actualCall + 4, ⟨statePtr s.cpu, headPtr s.cpu, queryPtr s.cpu, outputPtr s.cpu, s.cpu.sp⟩,
    tableWord s.cpu, s.cpu.mem.read64 (queryPtr s.cpu), s.slots, s.stateSize⟩

def slotAddress (s : Invocation) (i : Word) :=
  statePtr s.cpu + StreamAt.result (tableWord s.cpu) i

def logicalTable (s : Invocation) : Table :=
  { id := fun i => s.cpu.mem.read64 (slotAddress s i + 32)
    next := fun i => s.cpu.mem.read64 (slotAddress s i + 24) }

structure Entry (os : OS) (load : Load os.profile) (s : Invocation) : Prop where
  code : HasImage load.actualEntry s.cpu.mem
  pc : s.cpu.pc = load.actualEntry
  running : s.cpu.status = .Running
  valid : Valid (logicalTable s) s.count s.slots
  listHead : s.cpu.mem.read64 (headPtr s.cpu) = head s.slots
  layout : ∀ i : Word, i.toNat < s.count →
    ∃ l : StreamAt.Layout (tableWord s.cpu) i, l.stateBase = statePtr s.cpu ∧ l.stateSize = s.stateSize
  extents : Extents os.profile (publicKey load s)
  link : s.cpu.readReg64 (.gpr 30) = load.actualCall + 4
  stateAligned : (statePtr s.cpu).toNat % 8 = 0
  headAligned : (headPtr s.cpu).toNat % 8 = 0
  queryAligned : (queryPtr s.cpu).toNat % 8 = 0
  outputAligned : (outputPtr s.cpu).toNat % 8 = 0
  stackAligned : s.cpu.sp.toNat % 16 = 0
  tableReadable : s.cpu.mem.canRead (statePtr s.cpu + 928) 8 = true
  headReadable : s.cpu.mem.canRead (headPtr s.cpu) 8 = true
  queryReadable : s.cpu.mem.canRead (queryPtr s.cpu) 8 = true
  outputWritable : s.cpu.mem.canWrite (outputPtr s.cpu) 8 = true
  slotReadable : ∀ i : Word, i.toNat < s.count →
    s.cpu.mem.canRead (slotAddress s i + 32) 8 = true ∧ s.cpu.mem.canRead (slotAddress s i + 24) 8 = true
  linked : LoadedCall os.profile load (load.actualCall + 4) s.cpu.mem.read8
    (fun a n => s.cpu.mem.canExec a n = true)

def registered (os : OS) : Machine os.profile where
  State := Invocation
  Memory := Memory
  admitted := Entry os
  key := publicKey
  completed := fun load s events t =>
    ∃ fetched, Complete load.actualEntry (publicKey load s).continuation s.cpu fetched t.cpu ∧
      t = {s with cpu := t.cpu} ∧ events = ⟨fetched.map Prod.fst, reads fetched, writes fetched⟩
  memory := fun s => s.cpu.mem
  store := fun s => s.cpu.mem.write64 (outputPtr s.cpu)
  outputBytes := fun s t i => some (t.cpu.mem.read8 (outputPtr s.cpu + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ outputPtr s.cpu + BitVec.ofNat 64 i) →
    t.cpu.mem.read8 a = s.cpu.mem.read8 a
  status := fun s => some (s.cpu.readReg64 (.gpr 0))
  returned := fun load s t =>
    t.cpu.pc = load.actualCall + 4 ∧ t.cpu.sp = s.cpu.sp ∧
    t.cpu.status = .Running ∧ saved t.cpu = saved s.cpu ∧ ambient t.cpu = ambient s.cpu

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.StreamFind.ARM64
