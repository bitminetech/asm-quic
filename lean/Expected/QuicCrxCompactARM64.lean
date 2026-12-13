import Arm64.Trusted.ISA.Semantics
import Expected.QuicCrxCompactLinked

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Profile Load Event)

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

abbrev reg (s : Arm64.State) (n : BitVec 5) : Word := s.readReg64 (.gpr n)

def words : List (BitVec 32) := (List.range (armBytes.length / 4)).map fun i =>
  (armBytes[4*i+3]!.toBitVec ++ armBytes[4*i+2]!.toBitVec) ++
    (armBytes[4*i+1]!.toBitVec ++ armBytes[4*i]!.toBitVec)

def program (base : Word) : Program := Program.ofWords base words

def site (base : Word) (i : Nat) : Word := offset base (4 * i)

def Image (base : Word) (mem : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := site base i
    a.toNat % 4 = 0 ∧ mem.canExec a 4 = true ∧ mem.read32 a = words[i]

structure State where
  cpu : Arm64.State
  outside : List (Region × Bool)

def observe (i : Instr) (s : Arm64.State) : Observation :=
  let access := match i with
    | .ldr _ w _ _ a => [Event.mk .read (evalAddrMode s a).1 w.bytes]
    | .str w _ a => [Event.mk .write (evalAddrMode s a).1 w.bytes]
    | .ldp w _ _ _ a => [Event.mk .read (evalAddrMode s a).1 (match w with | .W64 => 16 | .W32 => 8)]
    | .stp w _ _ a => [Event.mk .write (evalAddrMode s a).1 (match w with | .W64 => 16 | .W32 => 8)]
    | _ => []
  ⟨⟨.fetch, s.pc, 4⟩, access, []⟩

def step (base returnPC : Word) (s : State) (o : Observation) (t : State) : Prop :=
  s.cpu.pc ≠ returnPC ∧ s.cpu.status = .Running ∧
    ∃ i, (program base).fetchMem s.cpu.mem s.cpu.pc = some i ∧
      o = observe i s.cpu ∧ t = {s with cpu := (program base).evalInst i s.cpu}

def key {p : Profile} (l : Load p) (s : State) : Public :=
  ⟨reg s.cpu 0, reg s.cpu 1, s.cpu.sp, l.actualEntry, resume l⟩

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  pc : s.cpu.pc = l.actualEntry
  live : s.cpu.status = .Running
  link : reg s.cpu 30 = resume l
  image : Image l.actualEntry s.cpu.mem
  callerExec : s.cpu.mem.canExec l.actualCall (os.profile.callLength + 4) = true
  returnAlign : (resume l).toNat % 4 = 0
  spaceRead : s.cpu.mem.canRead (reg s.cpu 0) spaceSize = true
  spaceWrite : s.cpu.mem.canWrite (reg s.cpu 0) spaceSize = true
  blockRead : s.cpu.mem.canRead (reg s.cpu 1) Quic.Reference.CrxCompact.capacity = true
  blockWrite : s.cpu.mem.canWrite (reg s.cpu 1) Quic.Reference.CrxCompact.capacity = true

def frame (s t : State) : Prop :=
  (∀ r : BitVec 5, 9 < r.toNat → t.cpu.regs.read r = s.cpu.regs.read r) ∧
  {t.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem} = s.cpu ∧
  t.cpu.mem.perm = s.cpu.mem.perm ∧ t.outside = s.outside

def machine (os : OS) : Machine os.profile where
  State := State
  image := linkedImage os.profile
  key := key
  entry := Loaded os
  outside := State.outside
  step := fun l => step l.actualEntry (resume l)
  byte := (·.cpu.mem.read8)
  complete := fun l s => s.cpu.pc = resume l
  abi := fun l s t => t.cpu.pc = resume l ∧ t.cpu.status = .Running ∧ frame s t
  status := (reg ·.cpu 0)

def LinuxExpected : Prop := Baseline.Equal (requirements (machine .linux))
def MacosExpected : Prop := Baseline.Equal (requirements (machine .macos))
def WindowsExpected : Prop := Baseline.Equal (requirements (machine .windows))

end Quic.CrxCompact.ARM64
