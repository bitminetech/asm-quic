import Arm64.Trusted.ISA.Semantics
import Expected.QuicActionImages

namespace Quic.Action.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def program (entry : Address) : Program := Program.ofWords entry armWords

def site (entry : Address) (index : Nat) : Address := address entry (4 * index)

def HasImage (entry : Address) (m : Memory) : Prop :=
  ∀ i : Fin armWords.length, let pc := site entry i.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = armWords[i.val]

structure Input where
  cpu : State
  extent : Nat

def key {os : OS} (l : Load os.profile) (s : Input) : Registered.Public :=
  ⟨l.actualEntry, s.cpu.readReg64 .x0, s.extent, s.cpu.readReg64 .x1,
    s.cpu.readReg64 .x2, s.cpu.sp, continuation l,
    (s.cpu.mem.read64 (address (s.cpu.readReg64 .x0) 16)).toNat,
    (s.cpu.mem.read64 (address (s.cpu.readReg64 .x1) 8)).toNat⟩

structure Entry (os : OS) (l : Load os.profile) (s : Input) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  active : s.cpu.status = .Running
  pc : s.cpu.pc = l.actualEntry
  image : HasImage l.actualEntry s.cpu.mem
  geometry : Geometry os.profile imageArm (key (os := os) l s)
  x30 : s.cpu.readReg64 .lr = continuation l
  sp : s.cpu.sp.toNat % 16 = 0
  offset : s.cpu.mem.read64 (address (s.cpu.readReg64 .x0) 8) = 24
  size : (s.cpu.mem.read64 (s.cpu.readReg64 .x0)).toNat = s.extent
  listReadable : ∀ i w, i + w ≤ s.extent →
    s.cpu.mem.canRead (address (s.cpu.readReg64 .x0) i) w = true
  listWritable : ∀ i w, i + w ≤ s.extent →
    s.cpu.mem.canWrite (address (s.cpu.readReg64 .x0) i) w = true
  requestReadable : ∀ i w, i + w ≤ 16 →
    s.cpu.mem.canRead (address (s.cpu.readReg64 .x1) i) w = true
  outputWritable : s.cpu.mem.canWrite (s.cpu.readReg64 .x2) 8 = true

def observe (i : Instr) (s : State) : InstructionEvent :=
  match i with
  | .ldr _ size _ _ mode => ⟨s.pc, 4, some ((evalAddrMode s mode).1, size.bytes), none⟩
  | .str size _ mode => ⟨s.pc, 4, none, some ((evalAddrMode s mode).1, size.bytes)⟩
  | _ => ⟨s.pc, 4, none, none⟩

/-- The relation retires actual fetched instructions, ending at the first
arrival at the designated return PC. The program has no external hooks. -/
inductive Executes (base target : Address) :
    List InstructionEvent → State → State → Prop where
  | returned {s : State} (pc : s.pc = target) (alive : s.status = .Running) : Executes base target [] s s
  | next {trace : List InstructionEvent} {s t : State} {i : Instr}
      (inside : s.pc ≠ target) (alive : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (tail : Executes base target trace ((program base).evalInst i s) t) :
      Executes base target (observe i s :: trace) s t

def preserved (s t : State) : Prop :=
  { t with regs := s.regs, pc := s.pc, pstate := s.pstate, mem := s.mem } = s ∧
    ∀ i : BitVec 5, i ≠ 0 → (i.toNat < 9 ∨ 14 < i.toNat) → t.regs.read i = s.regs.read i

def registered (os : OS) : Model os.profile where
  Initial := Input
  Final := State
  image := imageArm
  initial := Entry os
  key := key (os := os)
  kind := fun s => s.cpu.mem.read64 (s.cpu.readReg64 .x1)
  execute := fun l s trace effects t => Executes l.actualEntry (continuation l) trace s.cpu t ∧ effects = []
  before := fun s => s.cpu.mem.read8
  after := fun t => t.mem.read8
  status := fun t => t.readReg64 .x0
  abi := fun l s t => t.pc = continuation l ∧ t.status = .Running ∧ preserved s.cpu t

def LinuxExpected : Prop := Quic.Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Quic.Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Quic.Baseline.Equal (registered .macos).Requirements

end Quic.Action.ARM64
