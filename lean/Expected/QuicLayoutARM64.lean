import Expected.QuicLayoutContract
import Expected.QuicLayoutImages
import Arm64.Trusted.ISA.Semantics

namespace Quic.Layout.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract Registered

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

def words : List (BitVec 32) :=
  (List.range (armImage.length / 4)).map fun (i : Nat) =>
    BitVec.ofNat 32 (EthLib.Base.ByteOrder.ofLE
      (Vector.ofFn fun j : Fin 4 => armImage[4 * i + j.val]!))

def program (base : Address) : Program := Program.ofWords base words

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let addr := base + BitVec.ofNat 64 (4 * i.val)
    addr.toNat % 4 = 0 ∧ m.canExec addr 4 = true ∧ m.read32 addr = words[i.val]

def configPtr (s : State) := s.readReg64 (.gpr 0)
def extentPtr (s : State) := s.readReg64 (.gpr 1)
def outputPtr (s : State) := s.readReg64 (.gpr 2)
def byteAt (s : State) (ptr : Address) : Bytes :=
  fun i => UInt8.ofBitVec (s.mem.read8 (ptr + BitVec.ofNat 64 i))

def key (os : OS) (load : Load os.profile) (s : State) : Registered.Public :=
  publicView load.actualEntry (configPtr s) (extentPtr s) (outputPtr s) s.sp
    (s.readReg64 (.gpr 30)) (byteAt s (extentPtr s)) (byteAt s (configPtr s))

def observe (s : State) (i : Instr) : Observation :=
  ⟨s.pc, [⟨.fetch, s.pc, 4⟩],
    match i with
    | .ldr _ .X64 _ (.gpr _) (.Offset (.gpr r) offset) =>
      [⟨.read, s.readReg64 (.gpr r) + offset, 8⟩]
    | _ => [],
    match i with
    | .str .X64 (.gpr _) (.Offset (.gpr r) offset) =>
      [⟨.write, s.readReg64 (.gpr r) + offset, 8⟩]
    | _ => []⟩

/-- A complete invocation retires its first fetched return. -/
inductive Fetched (prog : Program) : State → List Observation → State → Prop where
  | ret {s : State} {r : Reg}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some (.ret r)) :
      Fetched prog s [observe s (.ret r)] (prog.evalInst (.ret r) s)
  | next {s t : State} {i : Instr} {trace : List Observation}
      (running : s.status = .Running)
      (fetch : prog.fetchMem s.mem s.pc = some i)
      (continues : ∀ r, i ≠ .ret r)
      (remaining : Fetched prog (prog.evalInst i s) trace t) :
      Fetched prog s (observe s i :: trace) t

structure Entry (os : OS) (load : Load os.profile) (s : State) : Prop where
  running : s.status = .Running
  code : HasImage load.actualEntry s.mem
  pc : s.pc = load.actualEntry
  link : s.readReg64 (.gpr 30) = load.actualCall + 4
  configAligned : (configPtr s).toNat % 8 = 0
  extentAligned : (extentPtr s).toNat % 8 = 0
  outputAligned : (outputPtr s).toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  configExtent : (Region.mk (configPtr s) (key os load s).configExtent).Valid
  extentExtent : (Region.mk (extentPtr s) 16).Valid
  outputExtent : (Region.mk (outputPtr s) (key os load s).outputExtent).Valid
  codeExtent : (Region.mk load.actualEntry armImage.length).Valid
  configReadable : ∀ i, i + 8 ≤ (key os load s).configExtent →
    s.mem.canRead (configPtr s + BitVec.ofNat 64 i) 8 = true
  extentReadable : ∀ i, i + 8 ≤ 16 → s.mem.canRead (extentPtr s + BitVec.ofNat 64 i) 8 = true
  outputWritable : ∀ i, i + 8 ≤ (key os load s).outputExtent →
    s.mem.canWrite (outputPtr s + BitVec.ofNat 64 i) 8 = true
  outputConfig : (Region.mk (outputPtr s) (key os load s).outputExtent).Disjoint
    ⟨configPtr s, (key os load s).configExtent⟩
  outputExtents : (Region.mk (outputPtr s) (key os load s).outputExtent).Disjoint ⟨extentPtr s, 16⟩
  outputCode : (Region.mk (outputPtr s) (key os load s).outputExtent).Disjoint
    ⟨load.actualEntry, armImage.length⟩
  linked : LinkedCall os.profile load s.mem.read8
    (fun address n => s.mem.canExec address n = true)
    ⟨outputPtr s, (key os load s).outputExtent⟩

def ambient (s : State) : State :=
  {s with regs := RegFile.empty, pc := 0, mem := Memory.empty, pstate := PState.zero}

def registered (os : OS) : Machine os.profile where
  State := State
  image := armImage
  steps := words.length
  admitted := Entry os
  publicKey := key os
  configBytes := fun s => byteAt s (configPtr s)
  fetched := fun load s trace t => Fetched (program load.actualEntry) s trace t
  statusWord := fun s => some (configPtr s)
  read := fun s a => some (UInt8.ofBitVec (s.mem.read8 a))
  memoryFrame := fun s t => t.mem.perm = s.mem.perm
  returned := fun load s t =>
    t.pc = load.actualCall + 4 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ambient t = ambient s ∧
    ∀ r : BitVec 5, r = 18 ∨ 19 ≤ r.toNat → t.regs.read r = s.regs.read r

def LinuxExpected : Prop := Equal (registered .linux).Requirements
def WindowsExpected : Prop := Equal (registered .windows).Requirements
def MacosExpected : Prop := Equal (registered .macos).Requirements

end Quic.Layout.ARM64
