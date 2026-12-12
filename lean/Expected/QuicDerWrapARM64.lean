import Arm64.Trusted.ISA.Semantics
import Expected.QuicDerWrapBaseline

namespace Quic.DerWrap.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Profile Load)

inductive OS where | linux | macos | windows

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .macos => .macosArm
  | .windows => .windowsArm

abbrev g (n : BitVec 5) : Reg := .gpr n
abbrev reg (s : Arm64.State) (n : BitVec 5) : Word := s.readReg64 (g n)

def words : List (BitVec 32) :=
  [0xf9400825, 0x8b050000, 0xf9400c25, 0x8b050042, 0xf9400424,
   0x39400025, 0xaa0203e6, 0x38001445, 0xf102009f, 0x54000143,
   0xf104009f, 0x540000c3, 0x52801045, 0x38001445, 0xd348fc85,
   0x38001445, 0x14000003, 0x52801025, 0x38001445, 0x38001444,
   0xcb060046, 0x8b0400c6, 0xf9000066, 0xb40000a4, 0x38401405,
   0x38001445, 0xf1000484, 0x54ffffa1, 0xd2800000, 0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words

def site (base : Word) (i : Nat) : Word := atOffset base (4 * i)

def Image (base : Word) (mem : Memory) : Prop :=
  ∀ i : Fin words.length,
    let a := site base i
    a.toNat % 4 = 0 ∧ mem.canExec a 4 = true ∧ mem.read32 a = words[i.val]

structure State where
  cpu : Arm64.State
  sourceExtent : Nat
  destinationExtent : Nat
  outside : List (Region × Bool)

def observe (i : Instr) (s : Arm64.State) : Access :=
  match i with
  | .ldr _ w _ _ a => ⟨s.pc, 4, some ((evalAddrMode s a).1,w.bytes), none⟩
  | .str w _ a => ⟨s.pc, 4, none, some ((evalAddrMode s a).1,w.bytes)⟩
  | _ => ⟨s.pc, 4, none, none⟩

/-- All instructions are fetched and decoded from the current machine memory. -/
inductive Steps (base resume : Word) : Arm64.State → List Access → Arm64.State → Prop where
  | returned (s : Arm64.State) : s.pc = resume → s.status = .Running → Steps base resume s [] s
  | step {s t : Arm64.State} {i : Instr} {rest : List Access} :
      s.pc ≠ resume → s.status = .Running →
      (program base).fetchMem s.mem s.pc = some i →
      Steps base resume ((program base).evalInst i s) rest t →
      Steps base resume s (observe i s :: rest) t

def key {p : Profile} (l : Load p) (s : State) : Public :=
  let r := reg s.cpu
  let args := r 1
  let word := s.cpu.mem.read64
  ⟨l.actualEntry, continuation l, r 0, args, r 2, r 3, s.cpu.sp,
    s.sourceExtent, s.destinationExtent, (word (atOffset args 16)).toNat,
    (word (atOffset args 24)).toNat, (word (atOffset args 8)).toNat⟩

structure Loaded (os : OS) (l : Load os.profile) (s : State) : Prop where
  linkEntry : l.linkedEntry = linkedEntry os.profile
  linkCall : l.linkedCall ∈ linkedCalls os.profile
  pc : s.cpu.pc = l.actualEntry
  live : s.cpu.status = .Running
  link : reg s.cpu 30 = continuation l
  stackAlign : s.cpu.sp.toNat % 16 = 0
  geometry : Geometry os.profile 120 (key l s)
  borrowed : Borrowed os.profile 120 (key l s) s.outside
  image : Image l.actualEntry s.cpu.mem
  returnExec : s.cpu.mem.canExec (continuation l) 4 = true
  returnAlign : (continuation l).toNat % 4 = 0
  tagRead : s.cpu.mem.canRead (reg s.cpu 1) 1 = true
  tagValid : PermittedTag (UInt8.ofBitVec (s.cpu.mem.read8 (reg s.cpu 1)))
  argsRead : ∀ i ∈ [8, 16, 24], s.cpu.mem.canRead (atOffset (reg s.cpu 1) i) 8 = true
  sourceRead : ∀ i < (key l s).count, s.cpu.mem.canRead (atOffset (input (key l s)) i) 1 = true
  destinationWrite : ∀ i < size (key l s), s.cpu.mem.canWrite (atOffset (output (key l s)) i) 1 = true
  writtenWrite : s.cpu.mem.canWrite (reg s.cpu 3) 8 = true

def frame (s t : State) : Prop :=
  (∀ r : BitVec 5, 6 < r.toNat → t.cpu.regs.read r = s.cpu.regs.read r) ∧
  {t.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem} = s.cpu ∧
  t.cpu.mem.perm = s.cpu.mem.perm ∧ t.sourceExtent = s.sourceExtent ∧ t.destinationExtent = s.destinationExtent ∧ t.outside = s.outside

def machine (os : OS) : Model os.profile where
  State := State
  image := (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec
  entry := Loaded os
  key := key
  outside := State.outside
  run := fun l s es t => Steps l.actualEntry (continuation l) s.cpu es t.cpu ∧
    t.sourceExtent = s.sourceExtent ∧ t.destinationExtent = s.destinationExtent ∧ t.outside = s.outside
  byte := (·.cpu.mem.read8)
  word := (·.cpu.mem.read64)
  status := (reg ·.cpu 0)
  abi := fun l s t => t.cpu.pc = continuation l ∧ t.cpu.status = .Running ∧
    t.cpu.sp = s.cpu.sp ∧ frame s t
  frame := frame
  ordinary := fun base e => e.width = 4 ∧ ∃ i < words.length, e.pc = site base i

def LinuxExpected : Prop := Baseline.Equal (requirements (machine .linux))
def MacosExpected : Prop := Baseline.Equal (requirements (machine .macos))
def WindowsExpected : Prop := Baseline.Equal (requirements (machine .windows))

end Quic.DerWrap.ARM64
