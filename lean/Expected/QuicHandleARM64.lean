import Expected.QuicHandleContract
import Models.QuicRd8ARM64

namespace Quic.Handle.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def statePtr (s : State) := s.readReg64 (.gpr 0)
def tablePtr (s : State) := s.readReg64 (.gpr 1)
def stridePtr (s : State) := s.readReg64 (.gpr 2)
def slotPtr (s : State) := s.readReg64 (.gpr 3)
def outputPtr (s : State) := s.readReg64 (.gpr 4)
def generationPtr (s : State) := statePtr s + s.mem.read64 (slotPtr s)
def input (s : State) : Input :=
  ⟨s.mem.read64 (tablePtr s), s.mem.read64 (stridePtr s), s.mem.read64 (slotPtr s),
    s.mem.read32 (generationPtr s)⟩

def words : List (BitVec 32) :=
  [0xf9400065, 0xf9400026, 0xcb0600a6, 0x8b050005, 0xb94000a5,
   0xf9400047, 0xf10580ff, 0x54000080, 0xd2940368, 0xf2a00028,
   0x14000003, 0xd2945d28, 0xf2a00168, 0x9b087cc6, 0xd35cfcc6,
   0xd3607ca5, 0xaa0500c6, 0xf9000086, 0xd2800000, 0xd65f03c0]

def program (base : Address) : Program := Program.ofWords base words

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let addr := base + BitVec.ofNat 64 (4 * i.val)
    addr.toNat % 4 = 0 ∧ m.canExec addr 4 = true ∧ m.read32 addr = words[i.val]

def observe (s : State) (i : Instr) : Registered.TraceEvent :=
  (s.pc,
    match i with
    | .ldr _ width _ (.gpr _) (.Offset (.gpr r) offset) =>
      some (s.readReg64 (.gpr r) + offset, match width with | .W32 => 4 | _ => 8)
    | _ => none,
    match i with
    | .str .X64 (.gpr _) (.Offset (.gpr r) offset) => some (s.readReg64 (.gpr r) + offset, 8)
    | _ => none)

inductive Fetched (prog : Program) : State → List Registered.TraceEvent → State → Prop where
  | done (s : State) : Fetched prog s [] s
  | next {s u : State} {i : Instr} {events : List Registered.TraceEvent}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog (prog.evalInst i s) events u) :
      Fetched prog s (observe s i :: events) u

structure Entry (os : OS) (load : Load os.profile) (s : State) : Prop where
  running : s.status = .Running
  code : HasImage load.actualEntry s.mem
  pc : s.pc = load.actualEntry
  layout : StateLayout (input s) (statePtr s) (tablePtr s) (outputPtr s)
  link : s.readReg64 (.gpr 30) = load.actualCall + 4
  tableAligned : (tablePtr s).toNat % 8 = 0
  strideAligned : (stridePtr s).toNat % 8 = 0
  slotAligned : (slotPtr s).toNat % 8 = 0
  generationAligned : (generationPtr s).toNat % 8 = 0
  outputAligned : (outputPtr s).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  tableExtent : (Region.mk (tablePtr s) 8).Valid
  strideExtent : (Region.mk (stridePtr s) 8).Valid
  slotExtent : (Region.mk (slotPtr s) 8).Valid
  generationExtent : (Region.mk (generationPtr s) 4).Valid
  outputExtent : (Region.mk (outputPtr s) 8).Valid
  codeExtent : (Region.mk load.actualEntry 80).Valid
  tableReadable : s.mem.canRead (tablePtr s) 8 = true
  strideReadable : s.mem.canRead (stridePtr s) 8 = true
  slotReadable : s.mem.canRead (slotPtr s) 8 = true
  generationReadable : s.mem.canRead (generationPtr s) 4 = true
  outputWritable : s.mem.canWrite (outputPtr s) 8 = true
  outputTable : (Region.mk (outputPtr s) 8).Disjoint ⟨tablePtr s, 8⟩
  outputStride : (Region.mk (outputPtr s) 8).Disjoint ⟨stridePtr s, 8⟩
  outputSlot : (Region.mk (outputPtr s) 8).Disjoint ⟨slotPtr s, 8⟩
  outputCode : ∀ i j, i < 80 → j < 8 →
    load.actualEntry + BitVec.ofNat 64 i ≠ outputPtr s + BitVec.ofNat 64 j
  linked : LinkedCall os.profile load s.mem.read8
    (fun address n => s.mem.canExec address n = true) (slotPtr s) (stridePtr s) (outputPtr s)
    s.sp ((input s).stride == 352)

def ambient (s : State) : State :=
  {s with regs := RegFile.empty, pc := 0, mem := Memory.empty, pstate := PState.zero}

def registered (os : OS) : Machine os.profile where
  State := State
  Memory := Memory
  admitted := Entry os
  publicKey := fun load s => ⟨load.actualEntry, tablePtr s, stridePtr s, slotPtr s, generationPtr s,
    outputPtr s, s.sp, load.actualCall + 4, (input s).stride == 352⟩
  fetched := fun load s events t => events.length = (if (input s).stride == 352 then 17 else 18) ∧
    Fetched (program load.actualEntry) s events t
  input := input
  memory := State.mem
  store := fun s => s.mem.write64 (outputPtr s)
  outputBytes := fun s t i => some (t.mem.read8 (outputPtr s + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ outputPtr s + BitVec.ofNat 64 i) →
    t.mem.read8 a = s.mem.read8 a
  status := fun s => some (statePtr s)
  returned := fun load s t => t.pc = load.actualCall + 4 ∧ t.sp = s.sp ∧ t.status = .Running ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 5 → i ≠ 6 → i ≠ 7 → i ≠ 8 → t.regs.read i = s.regs.read i) ∧ ambient t = ambient s

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.Handle.ARM64
