import Expected.QuicConnFindContract
import Models.QuicRd8ARM64

namespace Quic.ConnFind.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def words : List (BitVec 32) :=
  [0xf9400024, 0xf100209f, 0x54000261, 0xf9400004, 0x92403c85,
   0xf941cc46, 0xeb0600bf, 0x540001c2, 0xf941c846, 0xd2813b07,
   0x9b0718a5, 0x8b050046, 0xb94004c7, 0x34000107, 0xf94030c7,
   0xeb0400ff, 0x540000a1, 0xf94004c7, 0xf10014ff, 0x54000040,
   0x14000002, 0xd2800005, 0xf9000065, 0xd2800000, 0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words

def HasImage (base : Word) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := base + BitVec.ofNat 64 (4 * i.val)
    a.toNat % 4 = 0 ∧ m.canExec a 4 = true ∧ m.read32 a = words[i.val]

abbrev g : BitVec 5 → Arm64.Reg := .gpr
def cid (s : State) := s.readReg64 (g 0)
def len (s : State) := s.readReg64 (g 1)
def node (s : State) := s.readReg64 (g 2)
def out (s : State) := s.readReg64 (g 3)
def size (s : State) := (s.mem.read64 (node s)).toNat

def input (s : State) : Inputs :=
  let length := s.mem.read64 (len s)
  let count := s.mem.read64 (node s + 920)
  let table := s.mem.read64 (node s + 912)
  ⟨length, if length = 8 then s.mem.read64 (cid s) else 0, table, count, fun index =>
    if index < count.toNat then
      let slot := node s + BitVec.ofNat 64 (ConnAt.slotOffset table.toNat index)
      ⟨s.mem.read32 (slot + 4), cidBytes (s.mem.read64 (slot + 96)), s.mem.read64 (slot + 8)⟩
    else ⟨0, cidBytes 0, 0⟩⟩

def key {os : OS} (load : Load os.profile) (s : State) : Registered.Public :=
  publicView load.actualEntry (cid s) (len s) (node s) (out s) s.sp
    (load.actualCall + 4) (size s) (input s)

structure Entry (os : OS) (load : Load os.profile) (s : State) : Prop where
  running : s.status = .Running
  code : HasImage load.actualEntry s.mem
  pc : s.pc = load.actualEntry
  layout : Layout os.profile (key load s)
  link : s.readReg64 (g 30) = load.actualCall + 4
  returnSeparate : ∀ i, i < 100 → load.actualCall + 4 ≠ load.actualEntry + BitVec.ofNat 64 i
  stackAligned : s.sp.toNat % 16 = 0
  tablePosition : (input s).table.toNat = ConnAt.tableOffset
  nodeReadable : ∀ i n, i + n ≤ size s →
    s.mem.canRead (node s + BitVec.ofNat 64 i) n = true
  lengthReadable : s.mem.canRead (len s) 8 = true
  cidReadable : (input s).length = 8 → s.mem.canRead (cid s) 8 = true
  outputWritable : s.mem.canWrite (out s) 8 = true
  linked : LinkedCall os.profile load s.mem.read8
    (fun a n => s.mem.canExec a n = true) (out s)

def observe (s : State) (i : Instr) : Registered.TraceEvent :=
  (s.pc,
    match i with
    | .ldr _ width _ (.gpr _) (.Offset (.gpr r) offset) =>
      some (s.readReg64 (g r) + offset, match width with | .W32 => 4 | _ => 8)
    | _ => none,
    match i with
    | .str .X64 (.gpr _) (.Offset (.gpr r) offset) => some (s.readReg64 (g r) + offset, 8)
    | _ => none)

inductive Fetched (prog : Program) (target : Word) : State → List Registered.TraceEvent → State → Prop where
  | done (s : State) (pc : s.pc = target) : Fetched prog target s [] s
  | next {s u : State} {i : Instr} {events : List Registered.TraceEvent}
      (running : s.status = .Running) (notReturn : s.pc ≠ target)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog target (prog.evalInst i s) events u) :
      Fetched prog target s (observe s i :: events) u

def ambient (s : State) : State :=
  {s with regs := RegFile.empty, pc := 0, mem := Memory.empty, pstate := PState.zero}

def registered (os : OS) : Machine os.profile where
  State := State
  Memory := Memory
  admitted := Entry os
  publicKey := key
  fetched := fun load => Fetched (program load.actualEntry) (load.actualCall + 4)
  input := input
  memory := State.mem
  writeOutput := fun s => s.mem.write64 (out s)
  outputBytes := fun s t i => some (t.mem.read8 (out s + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ out s + BitVec.ofNat 64 i) →
    t.mem.read8 a = s.mem.read8 a
  status := fun s => some (s.readReg64 (g 0))
  returned := fun load s t => t.pc = load.actualCall + 4 ∧ t.sp = s.sp ∧ t.status = .Running ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 4 → i ≠ 5 → i ≠ 6 → i ≠ 7 →
      t.regs.read i = s.regs.read i) ∧ ambient t = ambient s

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.ConnFind.ARM64
