import Arm64.Trusted.ISA.Semantics
import Expected.QuicAppPendingBaseline
import Models.QuicAppPendingLinked

namespace Quic.Expected.AppPending.ARM64

open Arm64
open Quic.Expected.AppPending.Baseline
open Quic.Put24.Contract (Profile Load)

private def packWords : List (BitVec 8) → List (BitVec 32)
  | a :: b :: c :: d :: rest => (d ++ c ++ b ++ a) :: packWords rest
  | _ => []

def words : List (BitVec 32) := packWords (Quic.AppPending.Linked.arm64.map UInt8.toBitVec)

def program (base : BitVec 64) : Program :=
  { Program.ofSvc noSyscalls with base, code := Quic.AppPending.Linked.arm64.map UInt8.toBitVec }

def site (base : BitVec 64) (index : Nat) : BitVec 64 := base + BitVec.ofNat 64 (4 * index)

def HasImage (base : BitVec 64) (mem : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := site base i.val
    pc.toNat % 4 = 0 ∧ mem.canExec pc 4 = true ∧ mem.read32 pc = words[i.val]

def observed (inst : Instr) (s : State) : Access :=
  match inst with
  | .ldr _ size _ _ mode => ⟨s.pc, 4, some ((evalAddrMode s mode).1, size.bytes), none⟩
  | .str size _ mode => ⟨s.pc, 4, none, some ((evalAddrMode s mode).1, size.bytes)⟩
  | _ => ⟨s.pc, 4, none, none⟩

/-- Each step decodes the current executable word. The caller's address
delimits executions, and observations contain only control and addresses. -/
inductive Executes (base stop : BitVec 64) : List Access → State → State → Prop where
  | done (s : State) (ret : s.pc = stop) : Executes base stop [] s s
  | step {es : List Access} {s t : State} {inst : Instr}
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (fetched : (program base).fetchMem s.mem s.pc = some inst)
      (tail : Executes base stop es ((program base).evalInst inst s) t) :
      Executes base stop (observed inst s :: es) s t

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

def key (os : OS) (load : Load os.profile) (args : Arguments) (slots : List (BitVec 64)) (s : State) : Public :=
  publicInputs load.actualEntry (returnPC load) s.sp args s.mem.read8 slots

structure Entry (os : OS) (load : Load os.profile) (args : Arguments)
    (slots : List (BitVec 64)) (s : State) : Prop where
  linked : load.linkedEntry = linkedEntry os.profile ∧ load.linkedCall ∈ linkedCalls os.profile
  pc : s.pc = load.actualEntry
  running : s.status = .Running
  arguments : s.readReg64 .x0 = args.state ∧ s.readReg64 .x1 = args.offset ∧
    s.readReg64 .x2 = args.selector ∧ s.readReg64 .x3 = args.output
  stackAligned : s.sp.toNat % 16 = 0
  link : s.readReg64 .lr = returnPC load
  linkExecutable : s.mem.canExec (returnPC load) 4 = true
  image : HasImage load.actualEntry s.mem
  geometry : Geometry os.profile (key os load args slots s)
  ownership : OwnedState s.mem.read8 (key os load args slots s)
  readable : ∀ location ∈ readPlan os.profile (key os load args slots s),
    s.mem.canRead location.1 location.2 = true
  writable : s.mem.canWrite args.output 8 = true

def registered (os : OS) : Model os.profile where
  State := State
  image := Quic.AppPending.Linked.arm64
  entry := Entry os
  key := key os
  run := fun load s es t => Executes load.actualEntry (returnPC load) es s t
  bytes := fun s => s.mem.read8
  status := fun s => s.readReg64 .x0
  abi := fun load s t => t.pc = returnPC load ∧ t.status = .Running ∧ t.sp = s.sp ∧
    (∀ i : BitVec 5, i ≥ 18 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧ t.vregs = s.vregs
  permissions := fun s t => ∀ addr, t.mem.perm addr = s.mem.perm addr
  effects := fun s t => t.trace = s.trace

end Quic.Expected.AppPending.ARM64
