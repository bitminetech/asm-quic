import Arm64.Trusted.ISA.Semantics
import Expected.QuicCryptoUnackedLinked

namespace Quic.CryptoUnacked.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Profile Load)

def words : List (BitVec 32) :=
  (List.range (armImage.length / 4)).map fun i =>
    armImage[4*i+3]!.toBitVec ++ armImage[4*i+2]!.toBitVec ++
      armImage[4*i+1]!.toBitVec ++ armImage[4*i]!.toBitVec

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def site (base : Address) (i : Nat) : Address := address base (4*i)

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := site base i.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]

def observation (inst : Instr) (s : Arm64.State) : Access :=
  match inst with
  | .ldp .W64 false _ _ mode => ⟨s.pc, 4, some ((evalAddrMode s mode).1, 16), none⟩
  | .ldr _ size _ _ mode => ⟨s.pc, 4, some ((evalAddrMode s mode).1, size.bytes), none⟩
  | .str size _ mode => ⟨s.pc, 4, none, some ((evalAddrMode s mode).1, size.bytes)⟩
  | _ => ⟨s.pc, 4, none, none⟩

/-- Only instructions fetched from executable memory retire. The run ends on
    first arrival at the continuation of the external caller. -/
inductive Executes (base stop : Address) : List Access → Arm64.State → Arm64.State → Prop where
  | done (s : Arm64.State) (ret : s.pc = stop) : Executes base stop [] s s
  | step {es : List Access} {s t : Arm64.State} {inst : Instr}
      (live : s.status = .Running) (notReturned : s.pc ≠ stop)
      (fetch : (program base).fetchMem s.mem s.pc = some inst)
      (tail : Executes base stop es ((program base).evalInst inst s) t) :
      Executes base stop (observation inst s :: es) s t

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

structure Guest where
  machine : Arm64.State
  layout : Layout
  sent : UInt64
  slots : Nat → Record
  outside : List (Region × Bool)

def key {os : OS} (l : Load os.profile) (s : Guest) : Public :=
  publicKey l s.machine.sp s.layout s.slots

def memReading (m : Memory) (a : Address) (size : Nat) : Prop :=
  m.canRead a size = true

structure Loaded (os : OS) (l : Load os.profile) (s : Guest) : Prop where
  linked : Linked os.profile l s.machine.mem.read8
  geometry : Geometry os.profile armImage.length (callerBytes os.profile).length (key (os := os) l s)
  borrowed : Borrowed os.profile armImage.length (callerBytes os.profile).length
    (key (os := os) l s) s.outside
  wellFormed : WellFormed s.layout s.slots
  layout : Agreement s.layout s.sent s.slots s.machine.mem.read8
  argState : s.machine.readReg64 (.gpr 0) = s.layout.state
  argRequest : s.machine.readReg64 (.gpr 1) = s.layout.request
  argResult : s.machine.readReg64 (.gpr 2) = s.layout.result
  pc : s.machine.pc = l.actualEntry
  running : s.machine.status = .Running
  image : HasImage l.actualEntry s.machine.mem
  readable : ∀ a n, (fits s.layout.stateRegion a n ∨ fits s.layout.requestRegion a n) →
    memReading s.machine.mem a n
  writable : s.machine.mem.canWrite s.layout.result 8 = true
  stackAligned : s.machine.sp.toNat % 16 = 0
  link : s.machine.readReg64 (.gpr 30) = returnPC l
  callerExecutable : s.machine.mem.canExec l.actualCall (callerBytes os.profile).length = true
  linkAligned : (returnPC l).toNat % 4 = 0

def preserved (s t : Arm64.State) : Prop :=
  (∀ i : BitVec 5, 12 < i.toNat → t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, mem := s.mem, pstate := s.pstate, pc := s.pc } = s

def registered (os : OS) : Model os.profile where
  State := Guest
  image := armImage
  codeSize := armImage.length
  callerSize := (callerBytes os.profile).length
  entry := Loaded os
  key := fun l => key (os := os) l
  outside := Guest.outside
  sent := Guest.sent
  slots := Guest.slots
  run := fun l s es t =>
    (∃ m, t = {s with machine := m} ∧ Executes l.actualEntry (returnPC l) es s.machine m)
  byte := fun s => s.machine.mem.read8
  status := fun s => s.machine.readReg64 (.gpr 0)
  abi := fun l s t => t.machine.pc = returnPC l ∧ t.machine.status = .Running ∧
    preserved s.machine t.machine
  permissions := fun s t => ∀ a, t.machine.mem.perm a = s.machine.mem.perm a
  effects := fun s t => t.machine.trace = s.machine.trace

end Quic.CryptoUnacked.ARM64
