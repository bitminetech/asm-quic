import Expected.QuicHeapRoomContract
import Arm64.Trusted.ISA.Semantics

namespace Quic.HeapRoom.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def orderPtr (s : State) := s.readReg64 (.gpr 0)
def outputPtr (s : State) := s.readReg64 (.gpr 1)
def input (s : State) : Input := s.mem.read32 (orderPtr s)

def words : List (BitVec 32) :=
  [0xb9400002, 0xd2800023, 0x9ac22063, 0xd1004063, 0xf9000023, 0xd2800000, 0xd65f03c0]

def observe (s : State) (i : Instr) : Registered.TraceEvent :=
  (s.pc,
    match i with
    | .ldr .W32 .W32 false (.gpr _) (.Offset (.gpr r) offset) => some (s.readReg64 (.gpr r) + offset, 4)
    | _ => none,
    match i with
    | .str .X64 (.gpr _) (.Offset (.gpr r) offset) => some (s.readReg64 (.gpr r) + offset, 8)
    | _ => none)

inductive Fetched (prog : Program) : State → List Registered.TraceEvent → State → Prop where
  | done (s : State) : Fetched prog s [] s
  | next {s u : State} {i : Instr} {trace : List Registered.TraceEvent}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog (prog.evalInst i s) trace u) :
      Fetched prog s (observe s i :: trace) u

def program (base : Address) : Program := Program.ofWords base words

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let addr := base + BitVec.ofNat 64 (4 * i.val)
    addr.toNat % 4 = 0 ∧ m.canExec addr 4 = true ∧ m.read32 addr = words[i.val]

structure Entry (os : OS) (load : Load os.profile) (s : State) : Prop where
  running : s.status = .Running
  code : HasImage load.actualEntry s.mem
  pc : s.pc = load.actualEntry
  orderValid : ValidOrder (input s)
  link : s.readReg64 (.gpr 30) = load.actualCall + 4
  inputAligned : (orderPtr s).toNat % 4 = 0
  outputAligned : (outputPtr s).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  inputExtent : (Region.mk (orderPtr s) 4).Valid
  outputExtent : (Region.mk (outputPtr s) 8).Valid
  codeExtent : (Region.mk load.actualEntry 28).Valid
  inputReadable : s.mem.canRead (orderPtr s) 4 = true
  outputWritable : s.mem.canWrite (outputPtr s) 8 = true
  outputInput : (Region.mk (outputPtr s) 8).Disjoint ⟨orderPtr s, 4⟩
  outputCode : ∀ i j, i < 28 → j < 8 →
    load.actualEntry + BitVec.ofNat 64 i ≠ outputPtr s + BitVec.ofNat 64 j
  linked : ∃ caller : Caller, caller.stateBase = s.readReg64 (.gpr 27) ∧
    caller.connection = s.readReg64 (.gpr 19) ∧ LinkedCall os.profile load s.mem.read8
      (fun address n => s.mem.canExec address n = true) (orderPtr s) (outputPtr s) caller

def ambient (s : State) : State :=
  {s with regs := RegFile.empty, pc := 0, mem := Memory.empty}

def registered (os : OS) : Machine os.profile where
  State := State
  Memory := Memory
  admitted := Entry os
  publicKey := fun load s => ⟨load.actualEntry, orderPtr s, outputPtr s, s.sp, load.actualCall + 4⟩
  fetched := fun load s events t => events.length = 7 ∧ Fetched (program load.actualEntry) s events t
  input := input
  memory := State.mem
  store := fun s => s.mem.write64 (outputPtr s)
  outputBytes := fun s t i => some (t.mem.read8 (outputPtr s + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ outputPtr s + BitVec.ofNat 64 i) →
    t.mem.read8 a = s.mem.read8 a
  status := fun s => some (orderPtr s)
  returned := fun load s t => t.pc = load.actualCall + 4 ∧ t.sp = s.sp ∧ t.status = .Running ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → i ≠ 3 → t.regs.read i = s.regs.read i) ∧ ambient t = ambient s

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.HeapRoom.ARM64
