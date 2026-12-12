import Arm64.Trusted.ISA.Semantics
import Expected.QuicAssignIDsBaseline

namespace Quic.AssignIDs.ARM64

open Arm64 Baseline
open Quic.Put24.Contract (Profile Load)

def words : List (BitVec 32) :=
  [0xf9400021, 0x8b010001, 0xf941d002, 0x8b020002, 0xf9443423, 0xf9441024, 0xd2802c05,
   0xeb04007f, 0x54000262, 0xf9444426, 0xd2800007, 0xb10004df, 0x54000100, 0x9b0508c8,
   0xf9401109, 0xb100053f, 0x54000041, 0xaa0803e7, 0xf9400d06, 0x17fffff8, 0xb40000e7,
   0xf9400829, 0xaa030929, 0xf90010e9, 0x91000463, 0xf9043423, 0x17ffffed, 0xd2800000,
   0xd65f03c0]

def image : List UInt8 :=
  (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def site (base : Address) (i : Nat) : Address := address base (4*i)

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := site base i.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]

def observation (inst : Instr) (s : Arm64.State) : Access :=
  match inst with
  | .ldr _ size _ _ mode => ⟨s.pc, 4, some ((evalAddrMode s mode).1, size.bytes), none⟩
  | .str size _ mode => ⟨s.pc, 4, none, some ((evalAddrMode s mode).1, size.bytes)⟩
  | _ => ⟨s.pc, 4, none, none⟩

/-- A step fetches the next word from live executable memory. -/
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

/-- The caller supplies the independent accessible extent in the layout
witness. The hardware argument registers supply the two actual pointers. -/
structure Guest where
  machine : Arm64.State
  layout : Layout
  input : Input
  outside : List (Region × Bool)

def key {os : OS} (l : Load os.profile) (s : Guest) : Public :=
  publicKey l s.machine.sp s.layout s.input

structure Loaded (os : OS) (l : Load os.profile) (s : Guest) : Prop where
  identity : l.linkedEntry = linkedEntry os.profile ∧ l.linkedCall ∈ linkedCalls os.profile
  geometry : Geometry os.profile (key (os := os) l s)
  borrowed : Borrowed os.profile (key (os := os) l s) s.outside
  wellFormed : WellFormed s.layout s.input
  layout : LayoutAgreement s.layout s.input s.machine.mem.read64
  argState : s.machine.readReg64 .x0 = s.layout.state
  argLocator : s.machine.readReg64 .x1 = s.layout.offset
  pc : s.machine.pc = l.actualEntry
  running : s.machine.status = .Running
  image : HasImage l.actualEntry s.machine.mem
  readable : ∀ a ∈ readAddresses (key (os := os) l s), s.machine.mem.canRead a 8 = true
  writable : ∀ a ∈ writeAddresses (key (os := os) l s), s.machine.mem.canWrite a 8 = true
  stackAligned : s.machine.sp.toNat % 16 = 0
  link : s.machine.readReg64 .lr = returnPC l
  linkExecutable : s.machine.mem.canExec (returnPC l) 4 = true
  linkAligned : (returnPC l).toNat % 4 = 0

def preserved (s t : Arm64.State) : Prop :=
  (∀ i : BitVec 5, 9 < i.toNat → t.regs.read i = s.regs.read i) ∧
  { t with regs := s.regs, mem := s.mem, pstate := s.pstate, pc := s.pc } = s

def registered (os : OS) : Model os.profile where
  State := Guest
  image := image
  entry := Loaded os
  key := fun l => key (os := os) l
  input := Guest.input
  outside := Guest.outside
  run := fun l s es t =>
    t.layout = s.layout ∧ t.input = s.input ∧ t.outside = s.outside ∧ Executes l.actualEntry (returnPC l) es s.machine t.machine
  byte := fun s => s.machine.mem.read8
  word := fun s => s.machine.mem.read64
  status := fun s => s.machine.readReg64 .x0
  abi := fun l s t => t.machine.pc = returnPC l ∧ t.machine.status = .Running ∧
    preserved s.machine t.machine
  permissions := fun s t => ∀ a, t.machine.mem.perm a = s.machine.mem.perm a
  effects := fun s t => t.machine.trace = s.machine.trace

end Quic.AssignIDs.ARM64
