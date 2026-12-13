import Expected.QuicConnFindODCIDContract
import Arm64.Trusted.ISA.Semantics

namespace Quic.ConnFindODCID.ARM64

open Arm64 Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def words : List (BitVec 32) :=
  [0xf9400089, 0xf100813f, 0x540006e3, 0xf940000a, 0xf100515f, 0x540006c8, 0xf941cc6b, 0xf941c86c,
   0x8b0c006c, 0xf9400021, 0xb400062b, 0xb9400589, 0x34000549, 0xf9400989, 0xb4000509, 0xf9400589,
   0xf100053f, 0x540004a1, 0xf9401189, 0xeb01013f, 0x54000441, 0xf9407589, 0xeb0a013f, 0x540003e1,
   0xf9400409, 0xf940798d, 0xeb0d013f, 0x54000361, 0xf9400809, 0xf9407d8d, 0xeb0d013f, 0x540002e1,
   0xf9400c09, 0xf940818d, 0xeb0d013f, 0x54000261, 0xf9400049, 0xf940158d, 0xeb0d013f, 0x540001e1,
   0xf9400449, 0xf940198d, 0xeb0d013f, 0x54000161, 0xf9400849, 0xf9401d8d, 0xeb0d013f, 0x540000e1,
   0xf9400c49, 0xf940218d, 0xeb0d013f, 0x54000061, 0xcb03018c, 0x14000007, 0x9127618c, 0xd100056b,
   0x17ffffd2, 0xd2800020, 0xd65f03c0, 0xd280000c, 0xf90000ac, 0xd2800000, 0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words

def HasImage (base : Word) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := base + BitVec.ofNat 64 (4 * i.val)
    a.toNat % 4 = 0 ∧ m.canExec a 4 = true ∧ m.read32 a = words[i.val]

abbrev g : BitVec 5 → Arm64.Reg := .gpr

def buffers (s : State) : Buffers :=
  ⟨s.readReg64 (g 0), s.readReg64 (g 1), s.readReg64 (g 2),
    s.readReg64 (g 3), s.readReg64 (g 4), s.readReg64 (g 5)⟩

def reader : Read Memory := ⟨Memory.read8⟩

structure Invocation where
  cpu : State
  extents : Extents

def key {os : OS} (load : Load os.profile) (s : Invocation) : Registered.Public :=
  ⟨load.actualEntry, buffers s.cpu, s.cpu.sp, load.actualCall + 4,
    reader.path s.cpu.mem (buffers s.cpu)⟩

structure Entry (os : OS) (load : Load os.profile) (s : Invocation) : Prop where
  running : s.cpu.status = .Running
  code : HasImage load.actualEntry s.cpu.mem
  pc : s.cpu.pc = load.actualEntry
  layout : Layout reader s.cpu.mem (buffers s.cpu) s.extents
      ⟨load.actualEntry,(image os.profile).length⟩ ⟨s.cpu.sp,0⟩
  link : s.cpu.readReg64 (g 30) = load.actualCall + 4
  returnSeparate : ∀ i, i < (image os.profile).length →
    load.actualCall + 4 ≠ load.actualEntry + BitVec.ofNat 64 i
  stackAligned : s.cpu.sp.toNat % 16 = 0
  readable : ∀ reg ∈ (buffers s.cpu).inputRegions s.extents,
    ∀ offset width, offset + width ≤ reg.size →
      s.cpu.mem.canRead (reg.base + BitVec.ofNat 64 offset) width = true
  writable : s.cpu.mem.canWrite (buffers s.cpu).output 8 = true
  linked : Linked os.profile load s.cpu.mem.read8
    (fun a n => s.cpu.mem.canExec a n = true)

def observe (s : State) (i : Instr) : List Event :=
  match i with
  | .ldr _ width _ (.gpr _) (.Offset (.gpr r) offset) =>
    [⟨.read,s.readReg64 (g r) + offset, match width with | .W32 => 4 | _ => 8⟩]
  | .str .X64 (.gpr _) (.Offset (.gpr r) offset) =>
    [⟨.write,s.readReg64 (g r) + offset,8⟩]
  | _ => []

inductive Fetched (prog : Program) (target : Word) : State → Trace → State → Prop where
  | done (s : State) (pc : s.pc = target) : Fetched prog target s ⟨[],[]⟩ s
  | next {s t : State} {i : Instr} {events : Trace}
      (running : s.status = .Running) (notReturn : s.pc ≠ target)
      (loaded : prog.fetchMem s.mem s.pc = some i)
      (remaining : Fetched prog target (prog.evalInst i s) events t) :
      Fetched prog target s ⟨⟨.fetch,s.pc,4⟩ :: events.fetches, observe s i ++ events.data⟩ t

def ambient (s : State) : State :=
  {s with regs := RegFile.empty, pc := 0, mem := Memory.empty, pstate := PState.zero}

def registered (os : OS) : Machine os.profile where
  State := Invocation
  Memory := Memory
  admitted := Entry os
  publicView := key
  inputExtents := Invocation.extents
  completed := fun load s tr t =>
    t.extents = s.extents ∧ Fetched (program load.actualEntry) (load.actualCall + 4) s.cpu tr t.cpu
  memory := fun s => s.cpu.mem
  answer := fun s => reader.answer s.cpu.mem (buffers s.cpu)
  store := fun s => s.cpu.mem.write64 (buffers s.cpu).output
  outputByte := fun s t i => some (t.cpu.mem.read8 ((buffers s.cpu).output + BitVec.ofNat 64 i))
  frame := fun s t => ∀ a, (∀ i, i < 8 → a ≠ (buffers s.cpu).output + BitVec.ofNat 64 i) →
    t.cpu.mem.read8 a = s.cpu.mem.read8 a
  status := fun s => some (s.cpu.readReg64 (g 0))
  returned := fun load s t =>
    t.cpu.pc = load.actualCall + 4 ∧ t.cpu.sp = s.cpu.sp ∧ t.cpu.status = .Running ∧
    (∀ i : BitVec 5, 19 ≤ i.toNat → t.cpu.regs.read i = s.cpu.regs.read i) ∧
      t.cpu.regs.read 18 = s.cpu.regs.read 18 ∧ ambient t.cpu = ambient s.cpu

def LinuxExpected : Prop := Quic.Baseline.Equal (registered .linux).Requirements
def WindowsExpected : Prop := Quic.Baseline.Equal (registered .windows).Requirements
def MacosExpected : Prop := Quic.Baseline.Equal (registered .macos).Requirements

end Quic.ConnFindODCID.ARM64
