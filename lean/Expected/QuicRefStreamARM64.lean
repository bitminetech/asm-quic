import Expected.QuicRefStreamContract
import Arm64.Trusted.ISA.Semantics

namespace Quic.RefStream.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def words : List (BitVec 32) :=
  [0xf9400021, 0x8b010001, 0xb9400423, 0xf941d404, 0xeb04007f, 0x54000182, 0xf941d004, 0x8b030865, 0x8b050465, 0x8b051484, 0x8b040005, 0xb94004a6, 0x340000a6, 0x794000a6, 0x79400427, 0x6b0700df, 0x54000040, 0xd2800004, 0xf9000044, 0xd2800000, 0xd65f03c0]

def program (base : Address) : Program := Program.ofWords base words

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let addr := base + BitVec.ofNat 64 (4 * i.val)
    addr.toNat % 4 = 0 ∧ m.canExec addr 4 = true ∧ m.read32 addr = words[i.val]

def ptr (s : State) (i : BitVec 5) : Address := s.readReg64 (.gpr i)
def state (s : State) := ptr s 0
def refWord (s : State) := ptr s 1
def output (s : State) := ptr s 2
def refOffset (s : State) := s.mem.read64 (refWord s)
def refAddr (s : State) := state s + refOffset s
def count (s : State) := s.mem.read64 (state s + 936)
def table (s : State) := s.mem.read64 (state s + 928)
def index (s : State) := s.mem.read32 (refAddr s + 4)
def slotAddr (s : State) := state s + selected (table s) (index s)
def stateSize (s : State) := (s.mem.read64 (state s)).toNat

def input (s : State) : Input :=
  ⟨refOffset s, table s, count s, index s, s.mem.read32 (slotAddr s + 4),
    s.mem.read16 (slotAddr s), s.mem.read16 (refAddr s + 2)⟩

structure Entry (os : OS) (load : Load os.profile) (s : State) : Prop where
  running : s.status = .Running
  code : HasImage load.actualEntry s.mem
  pc : s.pc = load.actualEntry
  layout : ∃ layout : Layout (state s) (refOffset s) (table s) (count s),
    layout.stateSize = stateSize s
  link : ptr s 30 = load.actualCall + 4
  refAligned : (refWord s).toNat % 8 = 0
  outputAligned : (output s).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  refExtent : (Region.mk (refWord s) 8).Valid
  outputExtent : (Region.mk (output s) 8).Valid
  codeExtent : (Region.mk load.actualEntry 84).Valid
  outputState : (Region.mk (output s) 8).Disjoint ⟨state s, stateSize s⟩
  outputRef : (Region.mk (output s) 8).Disjoint ⟨refWord s, 8⟩
  outputCode : ∀ i j, i < 84 → j < 8 →
    load.actualEntry + BitVec.ofNat 64 i ≠ output s + BitVec.ofNat 64 j
  refReadable : s.mem.canRead (refWord s) 8 = true
  countReadable : s.mem.canRead (state s + 936) 8 = true
  tableReadable : (index s).toNat < (count s).toNat → s.mem.canRead (state s + 928) 8 = true
  indexReadable : s.mem.canRead (refAddr s + 4) 4 = true
  usedReadable : (index s).toNat < (count s).toNat → s.mem.canRead (slotAddr s + 4) 4 = true
  genReadable : (index s).toNat < (count s).toNat → (input s).used ≠ 0 →
    s.mem.canRead (slotAddr s) 2 = true
  refGenReadable : (index s).toNat < (count s).toNat → (input s).used ≠ 0 →
    s.mem.canRead (refAddr s + 2) 2 = true
  outputWritable : s.mem.canWrite (output s) 8 = true
  linked : Linked os.profile load s.mem.read8

def observe (s : State) (ins : Instr) : Registered.TraceEvent :=
  (s.pc,
    match ins with
    | .ldr _ .X64 _ _ (.Offset (.gpr r) off) => some (ptr s r + off, 8)
    | .ldr _ .W32 _ _ (.Offset (.gpr r) off) => some (ptr s r + off, 4)
    | .ldr _ .H16 _ _ (.Offset (.gpr r) off) => some (ptr s r + off, 2)
    | _ => none,
    match ins with
    | .str .X64 _ (.Offset (.gpr r) off) => some (ptr s r + off, 8)
    | _ => none)

inductive Fetched (prog : Program) : State → List Registered.TraceEvent → State → Prop where
  | done (s : State) : Fetched prog s [] s
  | next {s u : State} {i : Instr} {events : List Registered.TraceEvent}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog (prog.evalInst i s) events u) :
      Fetched prog s (observe s i :: events) u

def steps : Path → Nat
  | .outOfTable => 10
  | .unused => 17
  | .stale => 21
  | .live => 20

def ambient (s : State) : State :=
  {s with regs := RegFile.empty, pc := 0, mem := Memory.empty, pstate := default}

def registered (os : OS) : Machine os.profile where
  State := State
  Memory := Memory
  admitted := Entry os
  publicKey := fun load s =>
    ⟨load.actualEntry, state s, refWord s, output s, s.sp, load.actualCall + 4,
      refOffset s, (input s).slotOffset, (input s).path⟩
  stateSize := stateSize
  fetched := fun load s es t => es.length = steps (input s).path ∧ Fetched (program load.actualEntry) s es t
  input := input
  memory := State.mem
  store := fun s => s.mem.write64 (output s)
  outputBytes := fun s t i => some (t.mem.read8 (output s + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ output s + BitVec.ofNat 64 i) →
    t.mem.read8 a = s.mem.read8 a
  status := fun s => some (ptr s 0)
  returned := fun load s t => t.pc = load.actualCall + 4 ∧ t.sp = s.sp ∧ t.status = .Running ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 →
      t.regs.read i = s.regs.read i) ∧ ambient t = ambient s

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.RefStream.ARM64
