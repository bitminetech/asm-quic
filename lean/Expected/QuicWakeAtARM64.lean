import Expected.QuicWakeAtContract
import Models.QuicRd8ARM64

namespace Quic.WakeAt.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def inputPtr (s : State) := s.readReg64 (.gpr 0)
def outputPtr (s : State) := s.readReg64 (.gpr 1)
def input (s : State) := s.mem.read64 (inputPtr s)
def current (s : State) := s.mem.read64 (outputPtr s)

def words : List (BitVec 32) :=
  [0xf9400009, 0xf940002a, 0xeb0a013f, 0x54000042, 0xf9000029, 0xd2800000, 0xd65f03c0]

def program (base : Address) : Program := Program.ofWords base words

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let addr := base + BitVec.ofNat 64 (4 * i.val)
    addr.toNat % 4 = 0 ∧ m.canExec addr 4 = true ∧ m.read32 addr = words[i.val]

structure Entry (os : OS) (load : Load os.profile) (s : State) : Prop where
  running : s.status = .Running
  code : HasImage load.actualEntry s.mem
  pc : s.pc = load.actualEntry
  link : s.readReg64 (.gpr 30) = load.actualCall + 4
  inputAligned : (inputPtr s).toNat % 8 = 0
  outputAligned : (outputPtr s).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  inputExtent : (Region.mk (inputPtr s) 8).Valid
  outputExtent : (Region.mk (outputPtr s) 8).Valid
  codeExtent : (Region.mk load.actualEntry 28).Valid
  inputReadable : s.mem.canRead (inputPtr s) 8 = true
  outputReadable : s.mem.canRead (outputPtr s) 8 = true
  outputWritable : s.mem.canWrite (outputPtr s) 8 = true
  outputInput : (Region.mk (outputPtr s) 8).Disjoint ⟨inputPtr s, 8⟩
  outputCode : ∀ i j, i < 28 → j < 8 →
    load.actualEntry + BitVec.ofNat 64 i ≠ outputPtr s + BitVec.ofNat 64 j
  linked : LinkedCall os.profile load s.mem.read8
    (fun address n => s.mem.canExec address n = true) (outputPtr s)

def ambient (s : State) : State :=
  {s with regs := RegFile.empty, pc := 0, mem := Memory.empty, pstate := PState.zero}

def registered (os : OS) : Machine os.profile where
  State := State
  Memory := Memory
  admitted := Entry os
  publicKey := fun load s => ⟨load.actualEntry, inputPtr s, outputPtr s, s.sp, load.actualCall + 4, input s, current s⟩
  fetched := fun load s events t => events.length = (if input s < current s then 7 else 6) ∧ Quic.Rd8.ARM64.Fetched (program load.actualEntry) s events t
  time := input
  wake := current
  memory := State.mem
  store := fun s => s.mem.write64 (outputPtr s)
  resultWord := fun s t => t.mem.read64 (outputPtr s)
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ outputPtr s + BitVec.ofNat 64 i) →
    t.mem.read8 a = s.mem.read8 a
  status := fun s => some (inputPtr s)
  returned := fun load s t => t.pc = load.actualCall + 4 ∧ t.sp = s.sp ∧ t.status = .Running ∧
    (∀ i : BitVec 5, i ≠ 0 → i ≠ 9 → i ≠ 10 → t.regs.read i = s.regs.read i) ∧ ambient t = ambient s

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.WakeAt.ARM64
